from itertools import product,combinations_with_replacement
from math import sqrt,acos,cos,pi,copysign
from random import Random
from time import monotonic
C=2/(3*sqrt(3))
def roots(u):
 if abs(u)<=C*(1+1e-10):
  a=acos(max(-1,min(1,u/C)))/3
  return [1+2/sqrt(3)*cos(a+j*2*pi/3) for j in (1,2,0)]
 q=abs(u)/2; v=(q+sqrt(q*q-1/27))**(1/3); w=1+copysign(v+1/(3*v),u)
 return [w]*3

def candidates(a,fullproof=False):
 # screen by pivotal selected-node signs, exact tie contradictions
 A=sum(a)
 for i in range(1,len(a)):
  if A<3*a[i]-1e-8:return False
 if A>3+1e-8:return False
 for i,j in combinations_with_replacement(range(1,len(a)),2):
  if i!=j and A>3*(1+a[i]+a[j])+1e-8:return False
 for i,j,k in combinations_with_replacement(range(1,len(a)),3):
  if i<j<k and A<3*(a[i]+a[j]+a[k])-1e-8:return False
 return True

def covered(a,samples=1):
 m=len(a)
 for sign in [1,-1]:
  aa=[sign*v for v in a];maxt=min([float((m+2)*(m+1)*m)]+[-6/v for v in aa if v<0])
  for t in sorted(set([maxt]+[C/abs(v) for v in aa if v and C/abs(v)<maxt])):
   opts=[(2 if v>0 else 0,) if abs(v)*t>C+1e-9 else (0,1,2) for v in aa]
   for q in range(1,samples+1):
    p=t*q/samples;vs=[roots(v*p) for v in aa]
    for node in product(*opts):
     d=sum(node)-3
     if not d:
      d=sum(v*(1-3*(i==1)) for v,i in zip(aa,node))
      if abs(d)<1e-10:continue
     value=sum(v[i] for v,i in zip(vs,node))-3
     if abs(value)<1e-11 or d*value<0:return True
 return False
def scan(m,N):
 tested=miss=0
 for tail in combinations_with_replacement(range(-N,N+1),m-1):
  a=[1.0]+[v/N for v in tail]
  if not candidates(a):continue
  tested+=1
  if not covered(a):
   if covered(a,5):continue
   miss+=1
   if miss<=10:print("possible",a,flush=True)
 print("m",m,"tested",tested,"possible",miss,flush=True)
if __name__=="__main__":
 start=monotonic()
 for m,N in [(4,12),(5,7),(6,4),(7,3)]:scan(m,N)
 print(monotonic()-start)
