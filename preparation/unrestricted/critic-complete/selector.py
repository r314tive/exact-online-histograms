"""Optional interoperability test. The actual selector module is the device under test.
Independent algebraic comparisons use the standalone polynomial verifier.
"""
from pathlib import Path
from fractions import Fraction as F
import runpy, os, sys
from functools import cache
from hashlib import sha256
wd=Path(__file__).resolve().parent
root=wd.parent
audit=runpy.run_path(str(wd/'audit.py'))
P,X,ZERO,ONE,divp,endpoint,log,empty=[audit[k] for k in (
    'P','X','ZERO','ONE','divp','endpoint','log','empty')]
assert __debug__
for p in (Path(__file__),wd/'audit.py',root/'shorter-q/exact_curve.py',root/'limit188/arc.py'):
    log('File SHA256',p.name,sha256(p.read_bytes()).hexdigest())
subject=runpy.run_path(str(root/'shorter-q/exact_curve.py'))
cases={
 'long':[F(9477,1000),F(19,2),F(2355,232)],
 'line':[F(21,2),F(106812,10000),subject['db']],
 'third':[F(1068122,100000),F(4063,380)],
 'arc':[F(11),F(1071,94)],
 'extra':[F(23,2),F(2846687,245800)],
 'free':[F(9541,820),F(759,65)],
 'wide':[F(1271,100),F(1272395,100000),subject['dt']]}
profile=tuple(map(F,('1/5','2/5','1/10','3/10','7/12','1/4','1/6','0')))
assert sum(profile[:4])==sum(profile[4:])==1
def check(source,records,params,d):
    stem,x,D=subject['options'](d)
    assert stem==audit['FAMILIES'][source][1]
    m=getattr(x,'m',0)
    K=X*X-m if m else X
    at=endpoint(K) if m else endpoint(F(0))
    def coord(v):
        assert getattr(v,'m',m)==m
        lhs,t,rhs=str(v).partition('~')
        assert not t or m
        return P([F(lhs),F(rhs if t else 0)])
    x0=coord(x)
    n,nodes,sig,newton,A,N,G,Z,mix,M,E,*other=params
    @cache
    def reduced(p):return divp(p,K)[1]
    @cache
    def ev(p):
        r=ZERO
        for a in reversed(p):r=reduced(r*x0+a)
        return r
    assert not reduced(coord(d)*ev(G)-ev(N)) and not reduced(coord(D)*ev(G)-ev(A))
    assert at(ev(sig.left_factor))>=0 and at(ev(sig.right_factor))>=0
    if source=='line':assert at(ev(audit['PHI']))<=0
    # Compare every output coefficient with the sum of Newton cardinal
    # polynomials applied to the raw nodes. Keep scales until the comparison.
    @cache
    def basis(weight):
        assert at(ev(weight))>0
        return tuple(ev(newton(tuple(weight(v) if i==j else F() for j,v in enumerate(nodes)))) for i in range(n+1))
    @cache
    def numerator(weight,values):
        return sum((c*t for c,t in zip(basis(weight),values,strict=True) if t),ZERO)
    @cache
    def same(value,p,w):
        return not reduced(coord(value)*ev(w)-p)
    def entries(row,prefix):
        for c,h in enumerate([row[prefix+'skip'],*row[prefix+'read']],-1):
            for key,v in h.items():
                assert at(coord(v))>0
                yield (c,int(key)),v
    doc,axes=subject['interpolate'](stem,x)
    f,mid,last=doc['layers']
    first,answers=records[0][0]
    assert f==first and [(r['read'],r['skip'])for r in mid]==answers and len(last)==188
    observed={(u,c,i):v for u,row in enumerate(mid) for (c,i),v in entries(row,'next_')}
    changes={}
    for flag,i,c,j,*vec in axes:
        assert flag==1 and len(vec)==8 and (i,c,j) not in changes
        changes[i,c,j]=vec
    evaluated=subject['apply'](doc,axes,m)(profile[:4],profile[4:])
    assert evaluated['layers'][:2]==[f,mid]
    nr=nt=0
    for i in range(188):
        cols=[r[1][i] for r in records]
        for key in set().union(*cols):
            num=numerator(Z,tuple(v.get(key,F()) for v in cols))
            assert same(observed.pop((*key,i),0),num,Z)
            nt+=1
        laws=[r[2][i] for r in records]
        actual=dict(entries(last[i],''))
        prof=dict(entries(evaluated['layers'][2][i],''))
        for key in set().union(*laws):
            val=(actual.pop(key,0),*changes.pop((i,*key),[0]*8))
            nums=[numerator(E[i],tuple(u)) for u in zip(*(law.get(key,(F(),)*9) for law in laws),strict=True)]
            assert all(same(v,p,E[i])for p,v in zip(nums,val,strict=True))
            assert same(prof.pop(key,0),sum((u*v for u,v in zip(nums[1:],profile,strict=True)),nums[0]),E[i])
            nr+=1
        assert not actual and not prof
    assert not changes and not observed
    log('PASS selected raw table and nonvertex profile',stem,'d',d,'x',x,'radicand',m,'checked column entries,raw laws',nt,nr)
for source,ds in cases.items():
    folder,stem,n,l,r=audit['FAMILIES'][source]
    records=[audit['read_machine'](audit['load'](root/folder/f'{stem}-{i}.json.gz')) for i in range(n+1)]
    params=audit['check_parameters'](source)
    for d in ds:check(source,records,params,d)
for d in [F(9476,1000),F(12723956,10**6)]:
    try:subject['options'](d)
    except ValueError:pass
    else:raise AssertionError(('should be rejected',d))
log('PASS interpolation module',sum(map(len,cases.values())),'accepted and 2 out-of-domain rational d rejected')
