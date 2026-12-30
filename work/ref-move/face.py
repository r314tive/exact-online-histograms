from pathlib import Path
import runpy, os, sys
from fractions import Fraction as Q
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
r=runpy.run_path(str(wd.parent/'common/rows.py'))
globals().update({k:v for k,v in r.items()if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
def y(s,b,t):return lin(*[(1,P((t,b),a(b,x)))for x in notin(s,b)])
def check(z):
 rem=basis.reduce(z)
 print('rem',[(lp.var[k]if k!=-1 else 1,str(v)) for k,v in rem.items()][:30])
for b in (1,):
 for x in notin(b):
    h=lin(*[(m,P((t,b),a(b,x)))for s in notin(x,b)for t,m in ((K[s],alpha),(W[s],omega))],(-6,unit))
    h0=lin(*[(m,P((t,b),a(b,x)))for s in notin(x,b)for t,m in ((K[s],alpha),(K[s]+2,gamma))],(-9,unit))
    print('x',x)
    check(h);check(h0)
    check(lin((1,h),*((m,S((t,b),sub(b,s)))for s in notin(x,b)for t,m in ((K[s],alpha),(W[s],omega),(K[s]+1,beta)))))
    for s in notin(b):
     L=lin((1,h),*((m,S((t,b),sub(b,s)))for t,m in ((K[s],alpha),(W[s],omega),(K[s]+1,beta))))
     if not basis.reduce(L):print('zero',s)
 for s in notin(b):
    print(s,support((K[s],b)),support((W[s],b)))
