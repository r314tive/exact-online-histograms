exec(open('filter7.py').read().rsplit("if __name__",1)[0])
M=(7,8,9)
TS=(-13,-12,-11,-10,-9)
J1=[[[polar(P,t,m) for P in V] for t in TS] for m in M]
def quartic(L,m0):
 if L[4]-4*L[3]+6*L[2]-4*L[1]+L[0]==0:return cubic(L)
 G=reducep(interp(L,TS[0]))
 d=deriv(G)
 U=cubic([at(d,i) for i in TS[:4]])
 A=-m0-1.00001;B=6*m0+1.00001
 W=[A]+sorted(t for t in U if A<t<B)+[B]
 g=[float(v) for v in G]
 def f(t):return (((g[4]*t+g[3])*t+g[2])*t+g[1])*t+g[0]
 roots=[]
 for a,b in zip(W,W[1:]):
  x,y=f(a),f(b)
  if x==0:roots.append(a)
  if y==0:roots.append(b)
  if x*y>=0:continue
  for _ in range(35):
   c=(a+b)/2
   if x*f(c)<=0:b=c
   else:a=c
  roots.append((a+b)/2)
 return roots
def testfull(S,R,A,C,detail=False,N=200):
 K,pre,base,H,poles=setup(S,R,A,C)
 assert len(H)==1
 pre=[[[[sum(A[j][l]*J[u][i][z] for j,i in enumerate(S)) for l in range(3)] for z in range(5)] for u in range(len(TS))] for J in J1]
 base=[[prod(t-V[i][0]-m*V[i][1] for i in K) for t in TS] for m in M]
 rng=Random(23571);cols=[max(map(abs,t)) for t in zip(*A)]
 for i in range(N):
  if i%2:
   ww=[rng.randint(-1000,1000) for z in A]
   vv=tuple(sum(a*w for a,w in zip(col,ww)) for col in zip(*A))
  else:
   vv=tuple(a*rng.randint(-1000,1000) for a in cols)
  if not vv[0] or not vv[1] or not vv[2]:continue
  p=(vv[1],-vv[0],0);q=(vv[2],0,-vv[0])
  sol=[]
  for h,m0 in enumerate(M):
   P=poly(pre[h],p);Q=poly(pre[h],q)
   L=[bez(x,y)//b for x,y,b in zip(P,Q,base[h])]
   if not any(L):break
   z=quartic(L,m0)
   if not z:return "miss",i
   sol.append(z)
  if len(sol)<3:continue
  ok=False
  for u,w in product(sol[0],sol[1]):
   if min(abs(2*w-u-z) for z in sol[2])>.0001:continue
   y=w-u;x=u-7*y
   if min(x,y,5-x-y)<-1.0001:continue
   if any(max(abs(x-V[k][0]),abs(y-V[k][1]))<1e-7 for k in K):continue
   ok=True; break
  if not ok:
   if detail:print(vv,sol)
   return "miss2",i
 return "survives",N
if __name__=="__main__":
 count=Counter();t=monotonic()
 for S,R,A,C in candidates3('filter7.log'):
  x,y=testfull(S,R,A,C,N=600);count[x]+=1
  if x=="survives":print("S",y,S,flush=True)
 print(count,monotonic()-t)
