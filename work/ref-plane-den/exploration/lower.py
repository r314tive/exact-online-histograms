exec(open('triples.py').read().split('if __name__')[0])
from fractions import Fraction as F
from math import gcd,factorial
from functools import reduce
def mul(A,t):return [b-a*t for a,b in zip(A+[0],[0]+A)]
def pol(A):
 B=[1]
 for t in A:B=mul(B,t)
 return B
def trim(A):
 while A and A[-1]==0:A.pop()
 return A
def deriv(A):return [i*x for i,x in enumerate(A) if i]
def negrem(A,B):
 A=A[:]
 while len(A)>=len(B):
  m=len(A)-len(B)
  A=trim([a*abs(B[-1])-(B[-1]>0 and 1 or -1)*A[-1]*b for a,b in zip(A,[0]*m+B)])
  d=reduce(gcd,A,0) or 1
  A=[x//d for x in A]
 return [-x for x in A]
def at(A,t):
 s=0
 for v in reversed(A):s=s*t+v
 return s
def div(A,t):
 B=[A[-1]]
 for v in A[-2:0:-1]:B.append(v+t*B[-1])
 return list(reversed(B))
def has(A,roots,b):
 A=trim(A)
 if not A:return True
 for t in roots:
  while not at(A,t):A=div(A,t)
 if len(A)<2:return False
 if not at(A,-1) or not at(A,b):return True
 seq=[A,deriv(A)]
 while len(seq[-1])>1:
  w=negrem(seq[-2],seq[-1])
  if not w:break
  seq.append(w)
 def V(t):
  signs=[v>0 for a in seq if (v:=at(a,t))]
  return sum(p!=q for p,q in zip(signs,signs[1:]))
 return V(-1)>V(b)
def pieces(S,h):
 U,V,W=S[(h+1)%3],S[(h+2)%3],S[h]
 D=sum(U)
 for j in range(3):
  for c in range(max(U[j],V[j]),W[j]):
   def make(u):
    i,k=u[(j+1)%3],u[(j+2)%3]
    R=[*range(i),*(D-c-z for z in range(k))]
    C=comb(c,u[j])*(-1)**k*factorial(D)//(factorial(i)*factorial(k))
    A=[v*C for v in pol(R)]
    return R,A+[0]*(D+1-len(A))
   R,A=make(U);T,B=make(V)
   yield set(R+T),D-c+1,A,B
def ismiss(p,r):
 return all(not has([b*r.denominator-a*r.numerator for a,b in zip(A,B)],L,Bd) for L,Bd,A,B in p)
def search(D):
 ratios=[]
 for m in range(1,26):
  for j in range(1,m+1):
   if gcd(m,j)!=1:continue
   for s in (-1,1):
    ratios.append(F(s*m,j))
    if m!=j:ratios.append(F(s*j,m))
 for S in orbit(D):
  paths=[list(pieces(S,h)) for h in range(3)]
  for r in ratios:
   v=next((i for i,p in enumerate(paths) if ismiss(p,r)),None)
   if v is not None:break
  print(D,S,v,r if v is not None else "unresolved",flush=True)
if __name__=="__main__":
 for D in (4,5,6):search(D)
