exec(open('enum_h.py').read().split("if __name__")[0])
def basic(v):return [1]+[(v>>i)&1 for i in range(k)]
basis=[basic(v) for v in allv]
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
def enumL(H):
 stats=[0]*6
 for P in combinations(base,6):
  coef=solve([basis[v]+[H[v]] for v in P])
  if not coef:continue
  stats[0]+=1
  L=tuple(sum(a*b for a,b in zip(basis[v],coef)) for v in allv)
  F=tuple(coef[-1]*v for v in H)
  if sum(f+l==0 for f,l in zip(F,L))!=6:continue
  stats[1]+=1
  T=[v for v in allv if F[v]+2*L[v]==0]
  if len(T)!=1 or sizes[T[0]]>1:continue
  stats[2]+=1
  if any(l and not f%l and -f//l>=3 or not l and not f for f,l in zip(F,L)):continue
  stats[3]+=1
  edges=[v for v in allv if F[v]*(F[v]+L[v])<0]
  if not edges:continue
  stats[4]+=1
  if all(sizes[v]>3 for v in edges):continue
  stats[5]+=1
  yield coef,P,T,edges
 print(stats)
if __name__=="__main__":
 out=open("L.csv","w")
 for i,ln in enumerate(open("h.csv")):
  H=tuple(map(int,ln.strip().split(',')))
  print(i,end=" ",flush=True)
  for coef,P,T,edges in enumL(H):
   out.write(','.join(map(str,[i]+list(coef)))+'\n')
 out.close()
 print("elapsed",monotonic()-start)
