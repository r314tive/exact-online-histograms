from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib
from pathlib import Path
from collections import Counter
import itertools
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
x=runpy.run_path(str(u/'ref-move/verify.py'))
A,I,P,lift,base,law=[x[k] for k in ('A','I','P','lift','base','law')]
K=(0,44,33,26,20)
W=(0,153,113,110,108)
def words(*v):return ''.join(sorted(map(str,v)))
def read(n):
 doc=base(n,P[0],P[0])
 _,T,F=doc['layers']
 atoms={}
 for l,m in enumerate(F):
    lifted=lift(law(m))
    atoms[l]=Counter({('S' if c==-1 else 'P')+w:v for (c,w),v in lifted.items()if c<0})
 def br(s,c,k=Q(1)):
    inc=(T[s]['next_read'][c] if c>=0 else T[s]['next_skip'])
    out=Counter()
    for l,v in inc.items():
      for w,a in atoms[int(l)].items():out[w]+=k*Q(v)*a
    return {int(l):k*Q(v)for l,v in inc.items()},out
 return atoms,br
def fmt(x):return ' '.join(f'{k}={v}' for k,v in sorted(x.items())if v)
if __name__=='__main__':
 print(sys.version,platform.platform(),platform.machine(),os.nice(0))
 for n in (188,189):
    print(n)
    atoms,br=read(n)
    for l,d in atoms.items():
        if any(s.startswith(('P011','S011','S112')) for s in d):print(l,fmt(d))
    for j in (2,3,4):
        for s,k,b in [(K[j],Q(123,2),'K'), (K[j]+2,Q(45,2),'Z'), (K[j]+1,Q(69),'R'), (W[j],Q(15,2),'X')]:
            inc,row=br(s,1,k)
            print(b,j,s,fmt(inc),'--',fmt(row))
    print()
