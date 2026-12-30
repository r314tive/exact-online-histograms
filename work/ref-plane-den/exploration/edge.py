exec(open('box.py').read().split("def enum")[0])
from fractions import Fraction as F
def arrays(D):
 G=list(product(range(D),repeat=2))
 bad=[i for i in G if sum(i)>D+1]
 good=[i for i in G if sum(i)<=D+1]
 m=(D-1)*(D-2)//2+1
 for extra in combinations(good,m-len(bad)):
  R=tuple(sorted([*bad,*extra]))
  if tuple(sorted((b,a) for a,b in R))<R:continue
  mat0=[[u**a*v**b for u,v in R] for a in range(D-2) for b in range(D-2-a)]
  C=solve(mat0)
  if not C or not all(C): continue
  yield dict(zip(R,C))
def sign(x):return (x>0)-(x<0)
def paths(D,R,axis,sg,strict=True):
 def table(i,k):return R.get((i,k) if axis==0 else (k,i),0)
 def df(i):return prod(i-j for j in range(D) if i!=j)
 # h/(U(x)) near (i,k) = V'(k) sum wi/(i-u) + r U'(i) sum wj/(k-v)
 def limit(i,k,e):
  if table(i,k):return sign(table(i,k)*df(k)*e)
  return sum(F(df(k)*table(u,k),i-u) for u in range(D) if u!=i),sum(F(sg*df(i)*table(i,v),k-v) for v in range(D) if v!=k)
 def small(j):return j in (1,D-3)
 P=[]
 for i,k in product(range(D-1),range(D)):
  d=sg*(-1)**(i-k)
  j=k if d>0 else k-1
  if sg and 0<=j<D-1 and small(j) and not small(i) and strict:continue
  if i+1+k+(d>0)>D+2:continue
  L=limit(i,k,1);H=limit(i+1,k,-1)
  if L!=H:P.append((L,H,i,k))
 return P
def val(L,t):return (L*10**10 if type(L)==int else L[0]+t*L[1])
def covers(P,t):
 a=sorted(tuple(sorted((val(L,t),val(H,t)))) for L,H,*_ in P)
 m=-10**10
 for l,h in a:
  if l>=m and m>-10**10:return False
  if l<=m:m=max(m,h)
 return m==10**10
def allcover(P):
 L=list(set(a for row in P for a in row[:2] if type(a)!=int))
 X={F(0),F(1)}
 for (a,b),(c,d) in combinations(L,2):
  if b!=d:
   q=(a-c)/(d-b)
   if 0<q<1:X.add(q)
 X=sorted(X)
 return all(covers(P,t) for t in (X[1:]+[(x+y)/2 for x,y in zip(X,X[1:])]))
if __name__=="__main__":
 for D in (4,5):
  best=0
  for R in arrays(D):
   p=[paths(D,R,axis,s) for axis in (0,1) for s in (-1,1)]
   count=sum(covers(P,t) for P in p for t in (.01,.2,.4,.7,.99,1))
   if count>best:print(D,count,R,flush=True);best=count
   if count!=24:continue
   if not all(covers(paths(D,R,axis,0),0) for axis in (0,1)):continue
   if all(allcover(P) for P in p):
    print("OK",D,R,p,flush=True)
    break
