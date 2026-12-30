"""Finite certificates covering all real parameters. No search.
The comparison with beta19/family.py comes after the independent checks.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from hashlib import sha256
from collections import Counter
import os,sys,runpy,platform,gzip,contextlib,io
if not __debug__:raise SystemExit('use python3 -IBS')
wd=Path(__file__).parent.resolve()
cfg=runpy.run_path(str(wd/'transfer.py'))
dec=runpy.run_path(str(wd/'verify.py'))
load=dec['load'];check=dec['check'];encode=cfg['encode']
A=tuple(range(5));I=A[1:]
Y=dec['Y'];idx=dec['idx'];cv=dec['cv']
H,R,Z,W,N,M,B0,B1=[cfg[k]for k in ('H','R','Z','W','N','M','B0','B1')]
zero=(Q(),)*9
def as_rows(pair):
    (doc,cols)=pair
    a={(l,c,y):tuple(map(Q,r))for _,l,c,y,*r in cols}
    assert len(a)==len(cols)
    law={(l,c,int(y)):(Q(x),*a.get((l,c,int(y)),zero[1:]))
         for l,row in enumerate(doc['layers'][2])for c,s in dec['transitions'](row)for y,x in s.items()}
    assert a.keys()<=law.keys()
    return law
def floor(u):return u[0]+min(u[1:5])+min(u[5:9])
def trdoc(doc):
    return {(k,c):{int(l):Q(x)for l,x in cells.items()}
        for k,r in enumerate(doc['layers'][1])for c,cells in dec['transitions'](r,True)}
def proves(weights,pm,qm,z):
    assert weights=={170:12,175:W,180:H,185:H,186:N}
    assert {k:m*pm[k]for k,m in weights.items()}=={
        170:Q(5,2)-z,175:Q(35,24)+z,180:Q(5,2)+z,185:Q(5,2)+z,186:Q(25,24)}
    assert max(pm[k]for k in pm if k not in weights)<=Q(161,1464)
    for k in (167,172,177,182):assert qm[k]*(Q(51,2)if k==167 else M)==Q(3,4)
    assert {qm[k]for k in [168,173,178,183]}=={Q(1,60)} and Q(1,60)<Q(12,61)-Q(161,1464)
def interval(lo,hi,Y12=Q(27,8)):
    assert lo[0]['layers'][:2]==hi[0]['layers'][:2]
    fields=[as_rows(lo),as_rows(hi)]
    signs=[]
    for z,obj in zip((Q(1,10),Z),(lo,hi),strict=True):
        w,p,q,s=check(obj,Y12=Y12)
        proves(w,p,q,z)
        signs.append(s)
    for g,active in [(0,p),(1,q)]:
        for l in active:
            assert any(k[:2]==(l,g)and v*signs[1].get(k,0)>0 for k,v in signs[0].items())
    assert {k:v for k,v in signs[0].items()if k[1]}=={k:v for k,v in signs[1].items()if k[1]}
    for f in fields:
        def obs(l,c,v):return [a+b for a,b in zip(f.get((l,-1,idx[v]),zero),f.get((l,c,idx[v]),zero))]
        u=obs(186,2,(0,0,1,2,4))
        assert N*(u[1]-u[3])==Q(25,24)
    print('PASS weighted p bounds, tight lambda event, q coefficients identical and strict price signs')
    # A common minimising input for each old part implies exact interpolation.
    for l in range(189):
        for v in dec['V']:
            choices=set(A)
            for f in fields:
                vrows=[f.get((l,c,cv[v,c]),zero)for c in A]
                low=min(vrows,key=lambda r:r[0])
                assert all(floor([t-u for t,u in zip(x,low)])>=0 for x in vrows)
                choices &= {c for c,r in enumerate(vrows)if r==low}
            assert choices
        for y in range(len(Y)):
            if not all(c in Y[y]for c in A):continue
            bad={2}if l in (172,175,186)else set()
            assert any(all((l,c,y)not in f for f in fields)for c in set(A)-bad)
    print('PASS 13230 common preparation minima on both anchors and all profile vertices, skip witnesses after transfers')
    tr=trdoc(hi[0])
    def column(l):return {(s,c):r[l]for (s,c),r in tr.items()if l in r}
    for l,m,s,k in [(175,W,33,2),(180,H,26,3),(185,H,20,4)]:
        assert column(l)=={(s,0):2*m/123}|{(s+1,j):m/69 for j in I if j!=k}
        assert column(l-3)=={(s,0):2*M/123}
    assert column(186)=={(33,0):2*N/123,(34,-1):N/69}
    assert column(173)=={(34,0):Q(45,69)}
    for f in fields:
        u=(0,1,3,4)
        one=(Q(1),*zero[1:])
        assert all(f[137,c,cv[u,c]]==one for c in A)
        for l,m,room in [(175,W,Q(923,288)),(186,N,Q(925,288))]:
            assert min(floor(f[l,c,cv[u,c]])for c in A)*m==room>Q(5,12)
        for l,y in [(180,21),(185,20)]:
            assert f[y,-1,y]==one and f[l,-1,y][0]*H==Q(61,24)>Q(5,12)
            assert not any(f[l,-1,y][1:])
    assert H-13==Q(5,12)
    print('PASS exact column support, dummy labels, donor reserves, and 5/12 transfer limit')
def plateau(hi,ext,Y12=Q(27,8)):
    doc,cols=hi
    assert doc==ext[0]
    f=as_rows(hi);g=as_rows(ext)
    assert f.keys()==g.keys()
    t={177:1,178:-M/45,182:-1,183:M/45}
    assert M==Q(289,12)and M/45==Q(289,540)
    tr=trdoc(doc)
    for l,s,m in [(177,26,Q(289,738)),(178,27,Q(15,23)),(182,20,Q(289,738)),(183,21,Q(15,23))]:
        assert {(u,c):r[l]for (u,c),r in tr.items()if l in r}=={(s,0):m}
    # coefficient of the scalar perturbation, after the second transition
    proj={k:x for k,r in tr.items()if (x:=sum(t.get(u,0)*b for u,b in r.items()))}
    assert proj=={(26,0):Q(289,738),(27,0):-Q(289,828),(20,0):-Q(289,738),(21,0):Q(289,828)}
    modes=Counter()
    for x in doc['layers'][0]:
        for r in x['next_read']:
            mu=tuple(672*sum(Q(q.get(str(k),0))for q in (r,x['next_skip']))for k in [26,27,20,21])
            modes[mu]+=1
            assert sum(a*proj[k,0]for a,k in zip(mu,[26,27,20,21]))==0
    assert sum(modes.values())==630
    print('PASS motion vanishes for all histories; first-layer patterns',' '.join(','.join(map(str,k))+' x'+str(v)for k,v in sorted(modes.items())))
    delta=(B1-B0)/2
    assert 0<delta<Q(1,1500)
    edits={}
    for l,c,j in product(t,A,(1,2)):
        key=(l,c,cv[(0,0,0,j),c])
        assert key in f and not any(f[key][1:5]) and floor(f[key])>=Q(1,18)>delta
        step=t[l]*delta*(3-2*j)
        edits[key]=(*zero[:7],step,-step)
    assert len(edits)==40
    assert all(tuple(x-y for x,y in zip(g[k],f[k]))==edits.get(k,zero)for k in f)
    for law,b in [(f,B0),(g,B1)]:
        jump=Counter()
        for (l,c,y),x in law.items():
            if l==177 and c in (-1,2):jump[Y[y]]+=x[7]-x[8]
        assert jump[(0,0,0,1,2)]==Q(3,289)+b-B0
        assert jump[(0,0,0,2,2)]==-b
        assert jump[(0,0,0,2,4)]==Q(6,289)
        assert sum(abs(v)for v in jump.values())==2*b
    w,p,q,s=check(ext,Y12=Y12)
    assert max(p.values())==Q(12,61) and max(q.values())==B1
    assert q[177]==q[182]==B1 and q[178]==q[183]==B1*M/45
    # Also check the q3-only convention used by the coordinator. The cap keeps
    # (B-B0)*q3 below the 1/100 clipping threshold, hence it remains affine.
    assert 0<2*delta<Q(1,750)<Q(1,100)
    forward=cfg['build'](R,two=(Y12==0),q3=True)
    ff=as_rows(forward)
    assert f.keys()==ff.keys()
    for k in f:
        y=edits.get(k,zero)[7]/2
        adjust=(y,0,0,0,0,-y,-y,3*y,-y)
        assert tuple(u-v for u,v in zip(ff[k],f[k]))==adjust
    w,p,q,s=check(forward,Y12=Y12)
    assert max(p.values())==Q(12,61) and max(q.values())==q[177]==q[182]==B1
    print('PASS q3-only convention and exact endpoint B=54/1663')
    print('PASS 40 centre-preserving edits to the q3,q4 coefficients, exact event 00022 and all endpoint checks')
def run():
    print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
    lo,hi=[load(wd.parent/'beta19'/(k+'.json.gz'))for k in ('anchor','end')]
    assert cfg['build'](Q(13),anchor_only=True)==lo
    assert cfg['build'](H)==hi
    _,p,q,_=check(load(wd.parent/'beta19/s0a.json.gz'),T=0)
    assert max(p.values())==Q(1,5) and max(q.values())==Q(3,98)
    interval(lo,hi)
    plateau(hi,load(wd/'right.json.gz'))
    for d,tag in [(Q(13),''),(Q(105,8),'target'),(Q(133,10),''),(H,''),(Q(14),'d14'),(R,'right')]:
        obj=cfg['build'](d)
        if tag:assert obj==load(wd/(tag+'.json.gz'))
        print('d',d,'bytes',len(encode(obj)),sha256(encode(obj)).hexdigest())
        if d not in (H,R):
            w,p,q,s=check(obj)
            assert max(p.values())==max(Q(12,61),5/(d+12)) and max(q.values())==cfg['cap'](d)
    print('PASS one-file generator, two anchors and all six independent replay points')
    beta=runpy.run_path(str(wd.parent/'beta19/family.py'))
    for d in [Q(13),Q(105,8),Q(133,10),Q(161,12)]:
        assert cfg['build'](d)==list(beta['build'](2*(d+12)/5))
    print('PASS equality of decoded output with beta19/family.py at 13, 105/8, 133/10, 161/12')
    for two,q3 in product((False,True),repeat=2):
        for d in [Q(13),Q(105,8),Q(14),R]:
            for arg,value in [('--B',cfg['cap'](d)),('--d',d)]:
                old=sys.argv
                try:
                    sys.argv=['transfer.py',arg,str(value)]+(['--two'] if two else [])+(['--q3'] if q3 else [])
                    data=io.BytesIO()
                    with io.TextIOWrapper(data)as out:
                        with contextlib.redirect_stdout(out):runpy.run_path(str(wd/'transfer.py'),run_name='__main__')
                        out.flush()
                        assert data.getvalue()==encode(cfg['build'](d,two=two,q3=q3))
                finally:sys.argv=old
    print('PASS command-line output --B and --d')
if __name__=='__main__':run()
