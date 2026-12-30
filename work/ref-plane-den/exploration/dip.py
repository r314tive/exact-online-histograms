exec(open('filter8.py').read().rsplit("if __name__",1)[0])
from math import sin,cos,pi
def hpoly(P,z=120):
 c={(0,0):z//prod(factorial(f) for f in P)}
 for i,(a,b,d) in enumerate(((1,0,0),(0,1,0),(-1,-1,5))):
  for j in range(P[i]):
   Q=Counter()
   for (u,v),f in c.items():
    Q[u,v]+=f*(d-j);Q[u+1,v]+=f*a;Q[u,v+1]+=f*b
   c=Q
 return c
def forms(R,A):
 Z=[hpoly(p) for p in R]
 P={(i,j):tuple(sum(z[i,j]*a[k] for z,a in zip(Z,A)) for k in range(3)) for i in range(6) for j in range(6-i)}
 assert not any(any(v) for (a,b),v in P.items() if a+b==5)
 return {k:v for k,v in P.items() if any(v)}
def expand(P,x,y):
 B={}
 for i in range(5):
  for j in range(5-i):
   t=[0,0,0]
   for (a,b),f in P.items():
    if i>a or j>b:continue
    u=x**(a-i)*y**(b-j)*comb(a,i)*comb(b,j)
    for k in range(3): t[k]+=f[k]*u
   B[i,j]=tuple(t)
 return B
U=[(cos(pi*k/16),sin(pi*k/16)) for k in range(32)]
def dip(P,x,y):
 Z=expand(P,x,y)
 H=Z[0,0];A=Z[1,0];B=Z[0,1];q=cross(A,B);a=dot(q,H)
 if not a:return 
 L={k:dot(q,v)/a for k,v in Z.items()}
 if L[2,0]>=-1 or L[0,2]>=-1 or 4*L[2,0]*L[0,2]<=L[1,1]**2:return
 X,Y=cross(B,H),cross(H,A)
 X={k:dot(X,v)/a for k,v in Z.items()}
 Y={k:dot(Y,v)/a for k,v in Z.items()}
 V=[tuple(sum((i+j==d)*s**i*t**j*b for (i,j),b in L.items()) for d in (2,3,4)) for s,t in U]
 for r in (.0625,.1,.125,.15,.2,.25,.3,.375,.45,.5,.625,.75,1,1.25):
  if min(x+1,y+1,(6-x-y)/1.415)<r:continue
  if max(1+r*r*(a1+r*(a2+r*a3)) for a1,a2,a3 in V)>=0:continue
  bmin=min(sum((r*s)**i*(r*t)**j*(X[i,j]*s+Y[i,j]*t) for i,j in L) for s,t in U)
  return (r,bmin)
def scan(P,step):
 for i in range(0,5*step+1):
  for j in range(0,5*step+1-i):
   x=i/step;y=j/step
   if x%1==0 and y%1==0:continue
   r=dip(P,x,y)
   if r:yield(*r,x,y)
if __name__=="__main__":
 for j,(S,R,A,C) in enumerate(candidates3('filter8.log')):
  P=forms(R,A)
  r=list(scan(P,8))
  if r:print(j,len(r),sorted(r,key=lambda t:-t[1])[:2],flush=True)
