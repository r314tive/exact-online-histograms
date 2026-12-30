exec(open('axesall.py').read().rsplit("if __name__",1)[0])
from time import monotonic
def mul(A,t,p=1):return [b*p-a*t for a,b in zip(A+[0],[0]+A)]
def polar(P,t,m):
 # x=t-m*y, z=5-t+(m-1)*y, m=2
 A=[1]
 for n,c,b in zip(P,(t,0,5-t),(-m,1,m-1)):
  for k in range(n):A=mul(A,k-c,b)
 return [x*120//prod(factorial(r) for r in P) for x in A]
def bez(p,q):
 # Bezoutian (P(X)Q(Y)-P(Y)Q(X))/(X-Y)
 a,b,c,d,e=p;u,v,w,x,y=q
 A=b*u-a*v;B=c*u-a*w;C=d*u-a*x;D=e*u-a*y
 E=C+c*v-b*w;F=D+d*v-b*x;G=e*v-b*y;H=G+d*w-c*x;I=e*w-c*y;J=e*x-d*y
 return (A*E-B*B)*(H*J-I*I)-(A*F-B*C)*(F*J-G*I)+(A*G-B*D)*(F*I-G*H)+(B*F-E*C)*(C*J-D*I)-(B*G-E*D)*(C*I-D*H)+(C*G-F*D)*(C*G-F*D)
def small(v):
 d=gcd(*v)
 if not d:return None
 if next(t for t in v if t)<0:d=-d
 return tuple(x//d for x in v)
G=[[gradients(4,P,Q) for Q in V] for P in V]
def tangent(S,R,A,C,m,Ts,J,detail=False):
 K=[i for i in T if i not in S]
 pre=[[[sum(A[j][l]*J[u][i][z] for j,i in enumerate(S)) for l in range(3)] for z in range(5)] for u in range(3)]
 base=[prod(t-V[i][0]-m*V[i][1] for i in K) for t in Ts]
 used=set(); data=[]
 for i in K:
  X,Y=mat(A,*zip(*(G[i][p] for p in S)))
  vv=small(cross(X,Y))
  if not vv:
   if X==(0,0,0) and Y==(0,0,0):continue
   vv=small(cross(max((X,Y),key=lambda p:sum(map(abs,p))),(1,2,3)))
  if not vv or vv in used:continue
  used.add(vv)
  P=tuple(tuple(dot(vv,v) for v in U) for U in pre)
  fac=[t-V[i][0]-m*V[i][1] for t in Ts]
  for j,Q,fg,w in data:
   L=[]
   for p,q,b,u,v in zip(P,Q,base,fac,fg):
    a=bez(p,q)
    assert a%(b*u*v)==0
    L.append(a//(b*u*v))
   if not any(L):continue
   # evaluate twice quotient at r=(t-T0)/step
   a=L[2]-2*L[1]+L[0];b=2*(L[1]-L[0])-a;c=2*L[0]
   if b*b-4*a*c<0:
    if detail:print("disc",i,j,vv,w)
    return 0
   # no roots on projected simplex range [-m-1, 6m+1]
   p=-m-1-Ts[0];q=6*m+1-Ts[0]
   f=(a*p+b)*p+c;g=(a*q+b)*q+c
   if f*g>0 and ((2*a*p+b)*(2*a*q+b)>=0 or a*f<0):
    if detail:print("bounds",i,j,vv,w)
    return 0
  data.append((i,P,fac,vv))
 return 1
def run():
 t=monotonic();counts=Counter()
 # Ts must have step 1
 args=[]
 for m in (2,-1):
  if m<0:continue
  Ts=(-6,-5,-4)
  J=[[polar(P,u,m) for P in V] for u in Ts]
  args.append((m,Ts,J))
 for j,(S,R,A,C) in enumerate(candidates()):
  if j%2000==0:print("step",j,counts,monotonic()-t,flush=True)
  for a in args:
   if not tangent(S,R,A,C,*a):break
  else:
   n=sum((C&m).bit_count()==4 for m in masks.values());counts[n]+=1
   print("survives",S,flush=True)
 print(counts,monotonic()-t,flush=True)
if __name__=="__main__":run()
