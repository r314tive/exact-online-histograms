from fractions import Fraction as F
from math import comb

def coeff(k,t,K):
 return F(comb(K,t),comb(k+K,t)) if k>=0 else F()
def val(D,t,s,K=9):
 m=D-3
 return sum(coeff(k,t,K)*(-1)**(D-k)*comb(s,D-k) for k in range(m+1))+(F(2,5)*coeff(m,t,K)*comb(s,2) if t==3 else F())
for K in [10]:
 for t in (3,5):
  for c in (1,2):
   prev=None
   print(K,t,c)
   for D in range(4,362,2):
    v=val(D,t,D+c,K)
    if not v or (prev is not None and v*prev<0):
     print("D=",D,"v=",v,"previous=",prev)
    if D<12: print(D,v)
    prev=v
