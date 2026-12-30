from itertools import product,combinations,permutations
from math import comb,prod,factorial,gcd
from functools import reduce
from fractions import Fraction as F
def pts(D):
 N=D+1
 return [(x,y,N-x-y) for x in range(N+1) for y in range(N+1-x)]
def leading(D,q):
 N=D+1;x,y,z=q
 p=(-1)**z*comb(N,z)*comb(x+y,x)
 return [p*comb(z,j-x) if x<=j<=x+z else 0 for j in range(N+1)]
def null(D,R):
 n=D+2
 A=list(map(list,zip(*(leading(D,q) for q in R))))
 piv=[];k=0
 for i in range(n+3):
  for j in range(k,n):
   if A[j][i]:break
  else:continue
  if j!=k:A[j],A[k]=A[k],A[j]
  piv.append(i)
  p=A[k][i]
  for l in range(n):
   if l==k:continue
   u=A[l][i]
   if not u:continue
   L=[p*a-u*b for a,b in zip(A[l],A[k])]
   d=gcd(*L)
   A[l]=[t//d for t in L] if d>1 else L
  k+=1
  if k==n:break
 if k<n:return
 s=[i for i in range(n+3) if i not in piv]
 p=prod(A[j][i] for j,i in enumerate(piv))
 Z=[None]*(n+3)
 for l,i in enumerate(s):Z[i]=tuple(p*(l==j) for j in range(3))
 for j,i in enumerate(piv):
  r=tuple(-A[j][m]*(p//A[j][i]) for m in s)
  if not any(r):return
  Z[i]=r
 d=gcd(*(gcd(*z) for z in Z))
 return [tuple(x//d for x in z) for z in Z]
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cal(D,P,Q,delta=(0,0,0)):
 v=1
 for a,b,c in zip(P,Q,delta):
  v*=prod(a+c-j for j in range(b))//factorial(b) if not c else prod(a+c-j for j in range(b))/factorial(b)
 return v
def gradients(D,P,Q):
 X,Y,Z=P;u,v,w=Q
 d0=[0,0]
 for i,dir in enumerate(((1,0,-1),(0,1,-1))):
  b=[]
  for j in range(1,3):
   b.append(cal(D,P,Q,tuple(j*k for k in dir))-cal(D,P,Q,tuple(-j*k for k in dir)))
  d0[i]=round(8*b[0]-b[1])
 return d0
def mat(A,B,C):
 return [tuple(sum(w*z[i] for w,z in zip(c,A)) for i in range(3)) for c in (B,C)]
def search(D):
 V=pts(D);N=D+1
 L=[tuple(V.index(tuple(P[i] for i in perm)) for P in V) for perm in list(permutations(range(3)))[1:]]
 G=[[gradients(D,P,Q) for Q in V] for P in V]
 # at offsets 1/2 or 1/4
 H={r:[[[cal(D,P,Q,(r*dx,r*dy,-r*(dx+dy))) for Q in V] for dx,dy in ((1,0),(0,1),(-1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1))] for P in V] for r in (.25,.375,.5)}
 count=0;ok=0;wins=0
 for S in combinations(range(len(V)),D+5):
  if any(tuple(sorted(l[i] for i in S))<S for l in L):continue
  count+=1
  R=[V[i] for i in S];A=null(D,R)
  if not A:continue
  ok+=1
  for i,t in enumerate(S):
   X,Y=mat(A,*zip(*(G[t][p] for p in S)))
   h=cross(X,Y);f=dot(h,A[i])
   if not f:continue
   B=[dot(h,z)/f for z in A]
   for r in (.25,.375,.5):
    if all(sum(u[k]*b for k,b in zip(S,B))<0 for u in H[r][t]):
     wins+=1;print("C",R,A,i,r,B,flush=True)
     break
 print("totals",D,count,ok,wins,flush=True)
if __name__=="__main__":search(4)
