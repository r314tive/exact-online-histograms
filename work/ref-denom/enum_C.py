exec(open('enum_L.py').read().split('def enumL')[0])
from math import isqrt
def extra(f,l,C):
 # f+l*n+C*n(n-1)/2=0 n>=3
 if not C:return (not f and not l) or (l and f%l==0 and -f//l>=3)
 b=2*l-C;d=b*b-8*C*f
 if d<0:return False
 r=isqrt(d)
 return r*r==d and any(j%(2*C)==0 and j//(2*C)>=3 for j in (r-b,-r-b))
def enumC(H):
 for P in combinations(base,6):
  coef=solve([basis[v]+[H[v]] for v in P])
  if not coef:continue
  L=tuple(sum(a*b for a,b in zip(basis[v],coef)) for v in allv)
  F=tuple(coef[-1]*v for v in H)
  if sum(f+l==0 for f,l in zip(F,L))!=6:continue
  edges=[v for v in allv if F[v]*(F[v]+L[v])<0]
  if all(sizes[v]>2 for v in edges):continue
  z=[-f-2*l for f,l in zip(F,L)]
  for T in (0,1,2,4,8,16):
   C=z[T]
   if z.count(C)!=1:continue
   if any(extra(f,l,C) for f,l in zip(F,L)):continue
   yield coef,C,P,T,edges

if __name__=="__main__":
 out=open("C.csv","w")
 for i,ln in enumerate(open("h.csv")):
  H=tuple(map(int,ln.strip().split(',')))
  print(i,end=" ",flush=True)
  c=0
  for coef,C,P,T,edges in enumC(H):
   out.write(','.join(map(str,[i]+list(coef)+[C]))+'\n')
   c+=1
  print(c,[[v for v in allv if H[v]*H[v^(1<<j)]<0 and not v>>j&1] for j in range(5)])
 out.close()
 print("elapsed",monotonic()-start)
