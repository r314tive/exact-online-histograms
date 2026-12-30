"""Diagnostic only. At a finite distance compare observed maps to the predicted limiting slope."""
import os,sys,platform,runpy,hashlib,math as m
from pathlib import Path
from fractions import Fraction as Q
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
root=Path(__file__).parent
numb=runpy.run_path(str(root/'numbers.py'))
fam=numb['famil']
K,W=numb['K'],numb['W']
def tm(d,x):
 a,b=1,x
 for _ in range(d):a,b=b,2*x*b-a
 return a
def f(d,b,s):
 c=m.cos(2*m.asin(m.sqrt(b))/d)
 return (1-tm(d,c-(1+c)*s))/2
def osc(d,M,u,s):
 lo,hi=0,m.pi/d
 for _ in range(70):
  alpha=(lo+hi)/2
  c=m.cos(alpha)
  z=m.sqrt((M+u)/(M-u*m.tan(alpha/2)**2))
  if (d-1)*alpha+2*m.atan(z*m.tan(alpha/2))<m.pi/2:lo=alpha
  else:hi=alpha
 angle=m.acos(c-(1+c)*s)
 return -(M+u*s)*m.cos((d-1)*angle+2*m.atan(z*m.tan(angle/2)))
def compare(n,d,large):
 S,xi=numb['opt'](d)
 r,beta=(Q(12),Q()) if large else numb['rb'](d)
 _,_,_,F,w=fam['params'](n,r)
 C,L,J=fam['abc'](n,r)
 step=Q(1,100000*d*d)
 s=float(step)
 flip=bool(large or d%2)
 x=m.cos(m.pi/(2*d))*(1-s)-s
 zz=-tm(d,x)
 rows=[]
 for ray in (2,4):
  q=(1-step,step*(ray==2),Q(0),step*(ray==4))
  pos=(ray==4)==flip
  t=Q((1+zz*(1 if pos else -1))/2)
  if large:
   a=Q((C+r*(1-s)+osc(d,C+r,-r,s)*(1 if pos else -1))/2)
   b=Q((L+r*s+osc(d,L,r,s))/2) if pos else L*t
   expect=((F-C-L)*K(d)+W(d,C+r,-r)+(W(d,L,r)+L*K(d)+r)/2+12*S)/w
  else:
   g=Q(beta*s*(1+zz)/(2*(1-x)))if pos else Q()
   a=(C+r)*t-g if flip else C*t+g
   b=J*t-a
   expect=((F+r)*K(d)+12*S)/w
  h=f(d,xi,s) if ray==2 else (1-s)*(1-f(d-1,1-xi,s))
  z=(12*Q(h)-6*(q[0]+q[1]))*(-1 if flip else 1)
  row=fam['build'](n,fam['P'][3],q,r,t,a,b,z,-1,1,flip)['layers'][2][172]
  rows.append(fam['obs'](row,0))
 got=fam['tv'](fam['delta'](*rows))/step
 ratio=float(got)/expect
 print(n,d,('weight'if large else 'finite'),'ratio %.10f'%ratio,flush=True)
 assert 0.99997<ratio<1.000001
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
for n in (189,188):
 for d in (2,3,4,5,8,15,16):compare(n,d,False)
 for d in (8,9,16,17,50,100):compare(n,d,True)
