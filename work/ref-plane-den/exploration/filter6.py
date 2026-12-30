exec(open('filter5.py').read().rsplit("if __name__",1)[0])
from math import sqrt
M=(7,8,9)
TS=(-13,-12,-11)
J1=[[[polar(P,t,m) for P in V] for t in TS] for m in M]
def quad(L):
 a=L[2]-2*L[1]+L[0];b=2*(L[1]-L[0])-a;c=2*L[0]
 if not a:
  if not b:return [] if c else None
  return [TS[0]-c/b]
 d=b*b-4*a*c
 if d<0:return []
 return [TS[0]+(-b+s*sqrt(d))/(2*a) for s in (-1,1)]
def fit(S,R,A,C):
 K,pre,base,H,poles=setup(S,R,A,C)
 v='generic'
 if len(H)>1:
  r=F(-H[0],H[1])
  v="int" if r.denominator==1 and int(r) in (V[i][0]+m*V[i][1] for i in K) else 'ext'
 pre=[[[[sum(A[j][l]*J[u][i][z] for j,i in enumerate(S)) for l in range(3)] for z in range(5)] for u in range(len(TS))] for J in J1]
 base=[[prod(t-V[i][0]-m*V[i][1] for i in K) for t in TS] for m in M]
 data=[]
 for i,(p,k) in enumerate(poles):
  P=[poly(pr,p) for pr in pre]
  for q,Q,j in data:
   if q==p: continue
   sol=[]
   for h,m0 in enumerate(M):
    L=[bez(x,y)//b//(t-V[k][0]-m0*V[k][1])//(t-V[j][0]-m0*V[j][1]) for x,y,b,t in zip(P[h],Q[h],base[h],TS)]
    if not any(L):break
    z=quad(L)
    if not z:return "miss",v
    sol.append(z)
   if len(sol)<3:continue
   ok=False
   for u,w in product(sol[0],sol[1]):
    if min(abs(2*w-u-z) for z in sol[2])>.0001:continue
    y=w-u;x=u-7*y
    if min(x,y,5-x-y)<-1.0001:continue
    if any(max(abs(x-V[k][0]),abs(y-V[k][1]))<1e-7 for k in K):continue
    if len(H)>1 and abs(u-r)<1e-7:continue
    ok=True; break
   if not ok:return "miss2",v
  data.append((p,P,k))
 return "survives",v
if __name__=="__main__":
 count=Counter();t=monotonic()
 for S,R,A,C in candidates3('filter5.log'):
  x,y=fit(S,R,A,C);count[x,y]+=1
  if x=="survives":print("S",y,S,flush=True)
 print(count,monotonic()-t)
