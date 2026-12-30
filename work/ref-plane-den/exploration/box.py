from itertools import product,combinations
from math import comb,prod,gcd
from functools import reduce
from time import monotonic
def solve(R):
 m=len(R)
 Z=[v[:] for v in R]
 for j in range(m):
  for u in range(j,m):
   if Z[u][j]:break
  else:return
  Z[j],Z[u]=Z[u],Z[j]
  a=Z[j];p=a[j]
  for u in range(j+1,m):
   b=Z[u];h=b[j]
   if h:
    for l in range(j+1,m+1):b[l]=b[l]*p-h*a[l]
 y=[0]*m+[1]
 for j in range(m-1,-1,-1):
  a=Z[j];h=-sum(a[l]*y[l] for l in range(j+1,m+1))
  p=a[j]
  if p!=1:
   for l in range(j+1,m+1):y[l]*=p
  y[j]=h
 d=reduce(gcd,y)
 if y[-1]<0:d=-d
 return tuple(v//d for v in y)
def enum(D):
 N=D+1;b=D-1
 # common vertical line C with D nodes
 for C in range(3):
  for X in combinations([x for x in range(N+1) if x!=C],b):
   for Y in combinations(range(N+1),b):
    G=list(product(X,Y))
    bad=[i for i in G if sum(i)>N]
    good=[i for i in G if sum(i)<=N]
    if len(bad)>(b-1)*(b-2)//2: continue
    for extra in combinations(good,(b-1)*(b-2)//2-len(bad)):
     R=tuple(sorted([*bad,*extra]))
     # h=sum P_uv(X,Y)coeff + U(X)(a0+a1Y) + V(Y)(a2+a3Y); V coefficient x is modulo L; U coeff x also.
     def U(x): return prod(x-r for r in X)
     def V(y): return prod(y-r for r in Y)
     def M(u,v,x,y): return prod(x-r for r in X if r!=u)*prod(y-r for r in Y if r!=v)
     def mat(x,y): return [U(x),U(x)*y,V(y),V(y)*y]+[M(u,v,x,y) for u,v in R]
     for Z in combinations(range(N-C+1),D):
      mat0=[mat(C,y) for y in Z]
      if D==5: mat0.append([0]*4+[1]*len(R))
      a=solve(mat0)
      if not a or not all(a[4:]) or not a[3]: continue
      assert all(sum(x*y for x,y in zip(row,a))==0 for row in mat0)
      yield D,C,X,Y,R,Z,a
def test(D,C,X,Y,R,Z,a):
 def U(x):return prod(x-r for r in X)
 def V(y):return prod(y-r for r in Y)
 def P(x,y):
  return U(x)*(a[0]+y*a[1])+V(y)*(a[2]+y*a[3])+sum(c*prod(x-r for r in X if r!=u)*prod(y-r for r in Y if r!=v) for c,(u,v) in zip(a[4:],R))
 def g(x,y):return (x-C)*U(x),(x-C)*V(y)
 def partial(f,x,y):
  return (45*(f(x+1,y)-f(x-1,y))-9*(f(x+2,y)-f(x-2,y))+f(x+3,y)-f(x-3,y))//60
 for u,v in R:
  if u+v>D+1: continue
  A=partial(P,u,v); B=partial(lambda t,s:P(s,t),v,u)
  L=(u-C)*prod(u-r for r in X if r!=u)
  M=(u-C)*prod(v-r for r in Y if r!=v)
  P0=P(u,v)
  def H(x,y):return -(P(x,y)-g(x,y)[0]*A/L-g(x,y)[1]*B/M)/P0
  for r in (.25,.375,.5,.625,.75,.875):
   if 2*r>D+2-u-v: continue
   if min(H(u+x*r,v+y*r) for x,y in ((1,0),(-1,0),(0,1),(0,-1)))<=0:continue
   if min(H(u+x*r,v+y*r) for x in (-1,1) for y in (-1,1))<=0:continue
   if min(min(H(u+x*r,v+i*r/16),H(u+i*r/16,v+x*r)) for x in (-1,1) for i in range(-16,17))<=0:continue
   print("OK",D,C,X,Y,R,Z,a,u,v,L,M,A,B,P0,r,flush=True)
   return True
if __name__=="__main__":
 for D in (4,5):
  i=w=0
  for data in enum(D):
   i+=1
   if test(*data):w+=1
   if w>20:break
  print(D,i,w,flush=True)
