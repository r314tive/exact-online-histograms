exec(open('filter6.py').read().rsplit("if __name__",1)[0])
from math import sqrt,acos,cos,pi
M=(7,8,9)
TS=(-13,-12,-11,-10)
J1=[[[polar(P,t,m) for P in V] for t in TS] for m in M]
def cubic(L):
 if L[3]-3*L[2]+3*L[1]-L[0]==0:return quad(L)
 d,c,b,a=reducep(interp(L,TS[0]))
 P=3*a*c-b*b;Q=2*b*b*b-9*a*b*c+27*a*a*d
 D=Q*Q+4*P*P*P
 if D>=0:
  def cb(t):return abs(t)**(1/3) if t>=0 else -abs(t)**(1/3)
  u=cb((-Q+sqrt(D))/2);v=cb((-Q-sqrt(D))/2)
  roots=[(u+v-b)/(3*a)]
  if D==0:roots.append((-(u+v)/2-b)/(3*a))
  return roots
 t=acos(max(-1,min(1,-Q/(2*(-P)**1.5))))/3
 return [(2*sqrt(-P)*cos(t+2*pi*k/3)-b)/(3*a) for k in range(3)]
def testone(S,R,A,C,detail=False):
 K,pre,base,H,poles=setup(S,R,A,C)
 v='generic'
 if len(H)>1:
  r=F(-H[0],H[1])
  v="int" if r.denominator==1 and int(r) in (V[i][0]+m*V[i][1] for i in K) else 'ext'
 pre=[[[[sum(A[j][l]*J[u][i][z] for j,i in enumerate(S)) for l in range(3)] for z in range(5)] for u in range(len(TS))] for J in J1]
 base=[[prod(t-V[i][0]-m*V[i][1] for i in K) for t in TS] for m in M]
 for p,k in poles:
  X,Y=mat(A,*zip(*(G[k][p] for p in S)))
  P=[poly(pr,p) for pr in pre]
  for a,b in ((1,0),(0,1),(1,-1),(1,1),(2,-1),(2,1),(-1,2),(1,2),(3,1),(3,-1),(1,3),(-1,3),(3,2),(3,-2),(2,3),(-2,3),(5,1),(5,-1),(1,5),(-1,5)):
   q=small(cross(tuple(a*x+b*y for x,y in zip(X,Y)),p))
   if not q:continue
   Q=[poly(pr,q) for pr in pre]
   sol=[]
   for h,m0 in enumerate(M):
    L=[bez(x,y)//b//(t-V[k][0]-m0*V[k][1]) for x,y,b,t in zip(P[h],Q[h],base[h],TS)]
    if not any(L):break
    z=cubic(L)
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
   if not ok:
    if detail:print(k,a,b,p,q,sol)
    return "miss2",v
 return "survives",v
if __name__=="__main__":
 count=Counter();t=monotonic()
 for S,R,A,C in candidates3('filter6.log'):
  x,y=testone(S,R,A,C);count[x,y]+=1
  if x=="survives":print("S",y,S,flush=True)
 print(count,monotonic()-t)
