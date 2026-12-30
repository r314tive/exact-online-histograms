from itertools import product,combinations,permutations
from math import comb,prod
def orbit(D):
 V=[(i,j,D-i-j) for i in range(D+1) for j in range(D-i+1)]
 for S in combinations(V,3):
  if any(tuple(sorted(tuple(v[i] for i in p) for v in S))<S for p in permutations(range(3))):continue
  if any(all(v[j] for v in S) for j in range(3)):continue
  if any(all(any(0<=q[j]<v[j] for j in range(3)) for v in S) for i in range(-1,D+3) for j in range(-1,D+2-i) for q in [(i,j,D-i-j)] if -1 in q):continue
  if any(all(max(u[j],v[j])>=w[j] for j in range(3)) for u,v,w in ((S[i],S[(i+1)%3],S[(i+2)%3]) for i in range(3))):continue
  yield S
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
def det(B):
 d=len(B);p=1;s=1
 Z=[row[:] for row in B]
 for i in range(d):
  for j in range(i,d):
   if Z[j][i]:break
  else:return 0
  if i!=j:s=-s;Z[i],Z[j]=Z[j],Z[i]
  for k in range(i+1,d):
   for j in range(i+1,d):
    u=Z[k][j]*Z[i][i]-Z[i][j]*Z[k][i]
    assert u%p==0
    Z[k][j]=u//p
  p=Z[i][i]
 return s*p
def res(A,B):
 m=len(A)-1;n=len(B)-1
 return det([[0]*i+A+[0]*(n-1-i) for i in range(n)]+[[0]*i+B+[0]*(m-1-i) for i in range(m)])
def interpolate(y):
 y=y[:];q=[1];g=[0]*len(y);j=0;d=1
 while y:
  assert y[0]%d==0
  for i,t in enumerate(q):g[i]+=t*(y[0]//d)
  y=[b-a for a,b in zip(y,y[1:])]; q=mul(q,j);j+=1;d*=j
 return trim(g)
def matrix(D,a,b,c,pure,x):
 d=D-1
 # F1=p(x)y F2=p(y)z F3=p(z)x or p(z)(z-d)
 px=prod(x-i for i in range(d))
 A=[-a*t for t in mul(pol(range(d)),D-x)]
 A[1]-=b*px
 if pure:B=[(-1)**D*a*t for t in pol(range(D-x-d,D-x+1))]
 else:B=[(-1)**d*a*x*t for t in pol(range(D-x-d+1,D-x+1))]
 B[1]-=c*px
 return A,B

def resultant_obstruction(a,b,c,pure):
 D=8
 Y=[res(*matrix(D,a,b,c,pure,x)) for x in range(129)]
 R=interpolate(Y)
 # 16x16 determinant entries have degree <= 8. Exact interpolation by forward differences.
 assert len(R)==65
 roots={}
 for t in range(-1,D+3):
  n=0
  while not at(R,t):
   n+=1;R=div(R,t)
  if n:
   roots[t]=n
   if t not in range(7):
    P,Q=map(trim,matrix(D,a,b,c,pure,t))
    while Q:P,Q=Q,negrem(P,Q)
    assert not has(P,{0},D-t+1)   # common y=0 has F1=0
 p=reduce(gcd,R)
 R=[x//p for x in R]
 print("res",a,b,c,pure,"integer factors",roots,"degree left",len(R)-1)
 assert not has(R,[],D+2)

def reject(D):
 ratios=[]
 for m in range(1,9):
  for j in range(1,m+1):
   if gcd(m,j)!=1:continue
   for s in (-1,1):
    ratios.append(F(s*m,j))
    if m!=j:ratios.append(F(s*j,m))
 unresolved=[];n=0
 for S in orbit(D):
  n+=1
  paths=[list(pieces(S,h)) for h in range(3)]
  more=set()
  for p in paths:
   for L,b,A,B in p:
    for t in L:
     H,G=trim(A[:]),trim(B[:])
     while len(H)>1 and len(G)>1 and not at(H,t) and not at(G,t):
      H,G=div(H,t),div(G,t)
     if at(H,t) and at(G,t):more.add(F(at(G,t),at(H,t)))
  for r in ratios+sorted(more):
   v=next((i for i,p in enumerate(paths) if ismiss(p,r)),None)
   if v is not None:break
  if v is None:unresolved.append(S)
  else:print(D,S,"zero",v,"ratio",r)
 print("degree",D,"orbits after filters",n,"unresolved by two-component directions",unresolved)
 if D!=8:assert not unresolved
 else:
  assert unresolved==[((0,0,8),(0,7,1),(7,1,0)),((0,1,7),(1,7,0),(7,0,1))]
  resultant_obstruction(10,-1,-3,True)
  resultant_obstruction(12,-1,14,False)
if __name__=="__main__":
 assert __debug__
 for D in (4,5,6,8):reject(D)
