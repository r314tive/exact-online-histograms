from itertools import combinations, permutations
from math import gcd
from functools import reduce
from time import monotonic
start=monotonic()
k=5;allv=list(range(1<<k))
sizes=[bin(i).count("1") for i in allv]
base=[v for v in allv if sizes[v]<=2]
triple=[v for v in allv if sizes[v]==3]
perms=[[sum(1<<p[j] for j in range(k) if v>>j&1) for v in allv] for p in permutations(range(k))]
def row(v):
 w=sizes[v]
 return tuple(0 if i&v!=i else (w-1)*(w-2)//2 if not i else 2-w if sizes[i]==1 else 1 for i in allv)
R=[row(v) for v in allv]
def kernel(T,S):
 r=len(T);Z=[[R[v][i] for i in S] for v in T]
 for j in range(r):
  for u in range(j,r):
   if Z[u][j]:break
  else:return
  Z[j],Z[u]=Z[u],Z[j]
  a=Z[j];p=a[j]
  for u in range(j+1,r):
   b=Z[u];h=b[j]
   if h:
    for l in range(j+1,r+1):b[l]=b[l]*p-h*a[l]
 y=[0]*r+[1]
 for j in range(r-1,-1,-1):
  a=Z[j];h=-sum(a[l]*y[l] for l in range(j+1,r+1))
  if not h:return
  p=a[j]
  if p!=1:
   for l in range(j+1,r+1):y[l]*=p
  y[j]=h
 d=reduce(gcd,y)
 if y[0]<0:d=-d
 return tuple(v//d for v in y)
def enumerateH():
 result=[]
 for r in range(len(triple)+1):
  t0=monotonic();count=0;good=0;nedge=0
  for T in combinations(triple,r):
   if any(tuple(sorted(p[v] for v in T))<T for p in perms):continue
   stabilizer=[p for p in perms[1:] if tuple(sorted(p[v] for v in T))==T]
   allowed=[v for v in base if not T or any(v&u==v for u in T)]
   for S in combinations(allowed,r+1):
    if any(tuple(sorted(p[v] for v in S))<S for p in stabilizer):continue
    count+=1
    y=kernel(T,S)
    if y is None:continue
    H=tuple(sum(h*R[v][i] for i,h in zip(S,y)) for v in allv)
    if H.count(0)!=15 or any(not H[v] for v in allv if sizes[v]>3):continue
    good+=1
    if not all(any(H[v]*H[v^(1<<j)]<0 for v in allv) for j in range(k)):continue
    nedge+=1;result.append(H)
  print(r,count,good,nedge,round(monotonic()-t0,2),flush=True)
 return result
if __name__=="__main__":
 res=enumerateH()
 print("H",len(res),"time",monotonic()-start)
 with open("h.csv","w") as f:
  for h in res:f.write(",".join(map(str,h))+"\n")
