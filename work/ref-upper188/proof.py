"""Finite premises for the C bound. No solution table, no search."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,resource,os,runpy,platform
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
print(sys.version,platform.platform(),platform.machine(),os.nice(0))
for f in [Path(__file__),u/'common/rows.py',u/'slicelower/transfer.py',u/'double188/incidence.py',u/'common/common.tex',u/'stop-seven/displaced.tex',u/'shorter-q/rank.tex']:
 print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
b=runpy.run_path(str(u/'common/rows.py'))
globals().update({k:v for k,v in b.items() if not k.startswith('__')})
al,be,ga,om=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
for r,j in permutations(I,2):
 o=notin(j,r)
 sk=sub(r,j)
 kr=(K[j],r);z=K[j]+2,r;t=W[j],r
 def tmp(x):return word(0,0,r,r,x)
 def Y1(w):return lin(*[(1,P(w,a(r,x)))for x in o])
 eq((be,P(Qb(j),U[j])),(-be,S(R(j,r),sk)),(-be,P(R(j,r),U[j])),(-2,unit),(-om,Y1(t)),(ga,Y1(z)))
 eq((ga,S(z,sk)),(-om,S(t,sk)),(be,S(R(j,r),sk)),(-9,unit))
 for w in [z,t]:
    assert sp[w]=={(-1,sk),(-2,U[j])}|{(-2,a(r,x))for x in o}
    for x in set(I)-{r}:
        for f in (P,S):
            v=sk if f==S else a(r,x)
            eq((1,f(t,v)),(-4,f(z,v)),*((1,f((K[j]+h,r),v))for h in (3,4,5)))
 assert sp[kr]=={(-1,sk),(-1,skip(j)),(-2,U[j]),(-2,word(0,0,r,r))}|{c for x in o for c in [(-1,tmp(x)),(-2,a(r,x)),(-2,word(0,0,r,x))]}
 assert (-1,tmp(j))not in sp[kr]
 for x in o:
    eq(*[(m,P((K[s]+v,r),a(r,x)))for s in notin(x,r)for v,m in [(0,al),(2,ga)]],(-9,unit))
    eq(*[(al,S((K[s],r),tmp(x)))for s in notin(x,r)],(-9,unit))
 eq((be,S(R(j,r),skip(j))),(-be,S(Qb(j),skip(j))),(-al,S(B(r),skip(j))))
 eq((1,proj(R(j,r),V(j,r))),(-3,P(R(j,r),V(j,r))),(1,S(R(j,r),skip(j))))
 assert foot(R(j,r))&shared=={V(j,k) for k in notin(j)}
 assert all(not(foot(R(j,r))&edges(k)) for k in notin(r))
 assert {v for c,v in sp[R(j,r)] if c==-1 and v.count(0)>=2 and len(set(v))==4}=={skip(j)}
 print('PASS local',r,j)
s=runpy.run_path(str(wd.parent/'slicelower/transfer.py'))
assert len(s['sel'])==251
for w in s['sel']:
    sk,pr=s['rows'][w][:2]
    h=set(pr)&shared
    if len(h)>=2:
        assert not any(set(pr)&edges(r) for r in I)
    if len(h)==1:
        v=next(iter(h))
        for r in I:
            hits=set(pr)&edges(r)
            if hits:
                assert r in v and len(hits)==1,(w,v,r,hits)
                x=next(k for k in I if k!=r and k in v)
                assert hits=={a(r,x)},(w,v,r,hits)
print('PASS all graph contact checks')
print('maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
