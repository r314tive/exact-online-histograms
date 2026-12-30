exec(open('filter4.py').read().rsplit("if __name__",1)[0])
from random import Random
def candidates3(name='filter4.log'):
 for l in open(name):
  if not l.startswith('S '):continue
  S=eval(l.split(' ',2)[2]);R=[V[i] for i in S]
  C=2**21-1-sum(2**i for i in S)
  yield S,R,null(4,R),C
def sample(S,R,A,C):
 K,pre,base,H,poles=setup(S,R,A,C)
 v='generic'
 if len(H)>1:
  r=F(-H[0],H[1])
  v="int" if r.denominator==1 and int(r) in (V[i][0]+m*V[i][1] for i in K) else 'ext'
 def reject(P,Q):
  L=[bez(x,y)//b for x,y,b in zip(P,Q,base)]
  if not any(L):return False
  g=reducep(interp(L,Ts[0]))
  if len(H)>1:
   while not at(g,r):g=[int(x) for x in div(g,r)]
  return not sturm(g,-m-1,6*m+1)
 B=[poly(pre,v) for v in [(1,0,0),(0,1,0),(0,0,1)]]
 for i,j in ((0,1),(1,2),(2,0)):
  if reject(B[i],B[j]):return "axis",v
 for p,i in poles:
  P=poly(pre,p)
  for Q in B:
   if reject(P,Q):return "tangent",v
 rng=Random(42)
 for i in range(60):
  pp=rng.choices(range(len(A)),k=4)
  vv=[sum(A[j][k]*rng.choice((-1,1)) for j in pp) for k in range(3)]
  if not vv[0] or not vv[1] or not vv[2]:continue
  if reject(poly(pre,(vv[1],-vv[0],0)),poly(pre,(vv[2],0,-vv[0]))):return "random",v
 return "survives",v
if __name__=="__main__":
 count=Counter();t=monotonic()
 for S,R,A,C in candidates3():
  x,y=sample(S,R,A,C);count[x,y]+=1
  if x=="survives":print("S",y,S,flush=True)
 print(count,monotonic()-t)
