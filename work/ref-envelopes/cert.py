"""Finite audit certificates, all comparisons here exact. Numerical illustrations in numbers.py."""
from fractions import Fraction as Q
import hashlib,sys,os,platform,math,runpy
from pathlib import Path
assert os.nice(0)>=15 and __debug__ and sys.flags.isolated
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
U=Path(__file__).resolve().parents[1]
print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),Path(__file__).name)
# x in [a,a+1]/n and y in [b,b+1]/n
n=256
scale=10**6
def root(k):
 t=math.isqrt(k*scale*scale)+1
 assert t*t>k*scale*scale
 return t
mx=0
for a in range(n):
 l1=2*((n-a)*scale+root(n*(n-a)))
 l2=2*((a+1)*scale+root(n*(a+1)))
 for b in range(n):
  l3=2*(b+1)*scale
  l4=n*scale+2*((n-b)*scale+root((n-b)*(3*n-a-b)))
  m=min(l1,l3)+min(l2,l4)
  mx=max(mx,m)
assert 3*mx<14*scale*n
print('D2 endpoint reverse bound',Q(mx,scale*n),'<14/3, rectangles',n*n)
C=Q(145,6)
lo,hi=Q(1414213,10**6),Q(1414214,10**6)
assert lo**2<2<hi**2
Klo=2*(1+lo)
du=2-lo
cap=1-1/(C-du)
assert max(Q(58,61),Q(50,53),(C-2+Q(14,3)/Klo)/C)<cap
assert cap>Q(9575,10000) and 1-1/(C-2+hi)<Q(9576,10000)
print('D2 universal coefficient bounded between .9575 and .9576 for stated expression')
# Exact certificate extending the original polynomial majorizations.
p=U/'ref-cycle-review/witness.py'
print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)
runpy.run_path(str(p),run_name='__main__')
