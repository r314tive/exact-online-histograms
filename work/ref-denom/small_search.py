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
def step(x,j):return tuple(v+(i==j) for i,v in enumerate(x))
def tryexchange(n,D):
 grid=list(product(range(D),repeat=n))
 A=[v for v in grid if sum(v)==D]
 B=[v for v in grid if sum(v)==D+1]
 C=[v for v in grid if sum(v)>D+1]
 P={v:[prod(comb(x,a) for x,a in zip(v,f)) for f in A] for v in B+C}
 def dot(v,S,co):return sum(P[v][i]*c for i,c in zip(S,co))
 for r in range(n,10):
  print("r",r,flush=True)
  for S in combinations(range(len(A)),r):
   sources=[[i for i in S if A[i][j]==1] for j in range(n)]
   if not all(sources):continue
   if n==3:
    perm=[(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
    if any(tuple(sorted(A.index(tuple(A[i][l] for l in p)) for i in S))<S for p in perm):continue
   for T in combinations([v for v in B if any(P[v][i] for i in S)],r):
    co=solve([[P[v][i] for i in S]+[-1] for v in T])
    if not co or not all(co):continue
    values={v:co[-1]-dot(v,S,co) for v in B}
    if sum(not h for h in values.values())!=r:continue
    edges=[[A[i] for i in sources[j] if values[step(A[i],j)]*co[S.index(i)]>0] for j in range(n)]
    if not all(edges):continue
    if any(comb(sum(v)-1,D)*co[-1]==dot(v,S,co) for v in C):continue
    print("S",[(A[i],c) for i,c in zip(S,co)],"den",co[-1],"T",T,"edges",edges,"values",values)
    return True
 return False
def plane():
 n=2;D=5
 grid=list(product(range(D),repeat=n))
 bad=[v for v in grid if sum(v)>6]
 good=[v for v in grid if sum(v)<=6]
 for rem in combinations(good,4):
  U=rem+tuple(bad)
  R=[[x**a*y**b for x,y in U] for a in range(3) for b in range(3-a)]
  co=solve(R)
  if not co or not all(co):continue
  vals={v:(-1)**sum(v)*c for v,c in zip(U,co)}
  edges=[[v for v in rem if 1<=v[j]<=2 and step(v,j) in rem and vals[v]*vals[step(v,j)]<0] for j in range(2)]
  if all(edges):print("rem",U,co,"edges",edges);return True
 return False
if __name__=="__main__":
 print("plane",plane(),flush=True)
 print("quartic",tryexchange(3,4))
