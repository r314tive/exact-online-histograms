"""Repeat the face tests, then verify the N sum and local sign data."""
from pathlib import Path
import runpy, os, sys
assert __debug__
wdA=Path(__file__).resolve().parent
envA=runpy.run_path(str(wdA.parent/'review-six/finite.py'))
globals().update({k:v for k,v in envA.items()if not k.startswith('__')})
seventh()
graph()
finite()
terms=[]
for i in I:
    N0=(K[i],0)
    Pr=(K[i]+1,0)
    w0=(W[i],0)
    terms.extend([(alpha,P(N0,U[i])),(alpha,S(N0,skip(i))),*((alpha,P(N0,v))for v in star(i))])
    eq((alpha,P(N0,U[i])),(beta,P(Qb(i),U[i])),(-beta,P(Pr,U[i])),
       (-omega6,S(w0,skip(i))),*((-omega6,P(w0,v))for v in star(i)),(-Q(13,2),unit))
    for r in notin(i):
        w=(W[i],r)
        z=(K[i]+2,r)
        k=(K[i],r)
        s=sub(r,i)
        eq((gamma6,S(z,s)),(gamma6,P(z,U[i])),*((gamma6,P(z,a(r,j)))for j in notin(r,i)),(-Q(45,2),unit))
        eq((alpha,P(k,U[i])),(gamma6,P(z,U[i])),(-18,unit))
        assert not any(proj(z,n(r,j))for j in notin(r,i))
        for j in notin(r,i):
            v=a(r,j)
            eq((2*gamma6,P(z,v)),(alpha,P(k,v)),(beta,P(R(i,r),v)),(-omega6,P(w,v)),(-12,unit))
            assert proj(z,v)==lin((3,P(z,v)),(-1,S(z,s)))
        assert sp[z]=={(-1,s),(-2,U[i])}|{(-2,a(r,j))for j in notin(i,r)}
eq(*terms,(-50,unit))
print('PASS total N count 50, four individual U bounds, 12 centre rows and 24 positive-star tests')
