"""Width-free finite inputs, directly on the exposed branch face. No terminal table."""
from pathlib import Path
import runpy, os, sys, platform
from fractions import Fraction as Q
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
wd=Path(__file__).resolve().parent
r=runpy.run_path(str(wd.parent/'common/rows.py'))
globals().update({k:v for k,v in r.items()if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
budget=[]
for i in I:
 v=U[i]; Ni=(K[i],0); Ci=(K[i]+2,0); wi=(W[i],0); Pi=(K[i]+1,0)
 eq((alpha,S(Ni,skip(i))),(gamma,S(Ci,skip(i))),(-9,unit))
 eq((alpha,P(Ni,v)),(-beta,P(h(i),v)),(-beta,P(Pi,v)),(omega,P(wi,v)),(-8,unit))
 eq((beta,P(Qb(i),v)),(beta,P(h(i),v)),(-6,unit))
 eq(*[(omega,(S if c==-1 else P)(wi,t)) for c,t in sp[wi]],(-Q(15,2),unit))
 assert wi in pure
 budget.extend([(alpha,P(Ni,v)),(alpha,S(Ni,skip(i))),*((alpha,P(Ni,V(i,j))) for j in notin(i))])
 allowed={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,j))for j in notin(i)}
 assert sp[h(i)]<=allowed
 supp=set.intersection(sp[Ni],*(sp[R(i,j)]for j in notin(i)))
 assert {x for x in supp if x[0]<0}==allowed
 for b in notin(i):
  g=(W[i],b)
  eq((beta,P(R(i,b),v)),(-beta,P(Qb(i),v)),(-Q(47,8),unit),
     *((gamma/4,P((K[i]+k,b),v)) for k in (3,4,5)),
     (omega/4,S(g,sub(b,i))),*((omega/4,P(g,a(b,l))) for l in notin(i,b)))
  assert word(*V(i,b),i)!=skip(i) and V(i,b)!=U[i]
eq(*budget,(-50,unit))
print('PASS width-free budget, U bounds, skip caps, 12 upper bounds 47/8 and V+r observable supports')

