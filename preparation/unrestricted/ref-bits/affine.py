"""Two independent hidden responses, four equations, affine p.
From unrestricted: python3 -IBS ref-bits/affine.py
The only other code loaded is this review's own recheck.py.
"""
import contextlib, runpy, hashlib, io
from pathlib import Path
src=Path('ref-bits/recheck.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='45128f4aacf80fd8e029f7e8e0f6e166da5e7a53963e7fef6495330ccb0c777a'
with contextlib.redirect_stdout(io.StringIO()) as buf:
    data=runpy.run_path(str(src))
for name in 'Q e w I A S T split hidden build signature intersect pairlabels check_changes diff baseprep PS tv obs product start time P R'.split():
    globals()[name]=data[name]
print(buf.getvalue().splitlines()[0])
print('sha script',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
print('recheck.py PASS')
eta=Q(1,20)
for mode,ts in [('188',(0,1)),('189',(0,1)),('low',(-27,27)),('F0',(0,)),('F+',(-Q(1,18),Q(1,18)))]:
    ts=tuple(map(Q,ts))
    cut,rest,portion,static=split(mode)
    (i,r),(a,b),_=hidden(mode)
    if static:prepar,statobs=signature(static)
    mins={}
    seen=0
    levels=[[],[],[]]
    affected={e(j)+o for j,o in product((i,r),(0,1))}
    assert cut not in affected and 170 not in affected
    assert 6*eta/212<=Q(1,500)
    for p,q,t in product(I,I,ts):
        rows=build(mode,p,q,t,0)
        anchor={}
        for x,y in [(0,0)]+[v for v in product((-1,0,1),repeat=2)if any(v)]:
            delta={}
            for l,row in rows.items():
                ln=row.copy()
                if l in affected:
                    j=i if l in (e(i),e(i)+1)else r
                    den=w(j)if l==e(j)else 540
                    sign=(1 if j==i else -1)*(1 if l==e(j)else -1)
                    if x==y==0:
                        levels[0].append(ln.get((-1,S(i,r)),0)*den)
                        if l==e(i):levels[1].append(ln.get((-1,S(i,r)),0)*den)
                        levels[2].extend(ln.get((c,T(k)),0)*den for c,k in product(A,(a,b)))
                    for c in A:
                        ln[c,T(a)]+=sign*(-1+eta*x)/den
                        ln[c,T(b)]+=sign*eta*y/den
                    key=-1,S(i,r)
                    ln[key]=ln.get(key,0)+sign*(1-eta*(x+y))/den
                sums,os=signature(ln)
                intersect(mins,l,sums)
                if x==y==0:anchor[l]=os[0]
                else:
                    d=diff(os[0],anchor[l])
                    if l in affected:
                        # Two independent coordinates are observable separately at last input 0.
                        assert d.get((0,*T(a)),0)==sign*eta*x/den
                        assert d.get((0,*T(b)),0)==sign*eta*y/den
                        assert d.get(S(i,r),0)==-sign*eta*(x+y)/den
                        assert d
                    else:assert not d
                if l==cut:
                    sums={k:(rest*sums.get(k,0)+portion*prepar.get(k,0))/(rest+portion)for k in sums.keys()|prepar.keys()}
                delta[l]=diff(sums,baseprep[l,p,q])
            check_changes(delta)
            seen+=1
    assert max(levels[1])<=107 and min(levels[2])>=12
    print(mode,'(i,r,a,b)',(i,r,a,b),'unshifted s range',str(min(levels[1])),str(max(levels[1])),
          'min unshifted read',str(min(levels[2])),'price outside',len(PS|affected),'corners',seen,'PASS')
assert Q(24,324)+Q(145,324)*(Q(206,7)-12)/182+Q(1,500)<Q(1,7)
assert Q(7,270)+Q(1,60)+Q(1,500)<Q(1,7)
assert Q(1,36)+Q(1,500)<Q(9,212)
assert Q(1,36)+Q(1,500)+Q(212,7*324)<Q(1,7)
print('extra joint sensitivity 6*eta/212 <= 1/500, eta <= 1/20; in F+ take eta<=B-B0')
print('PASS CPU seconds including recheck',round(time.process_time()-start,2))
