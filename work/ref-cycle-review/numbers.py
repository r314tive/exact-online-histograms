"""Illustrations only, using binary64. The proof uses no numerical minimization."""
from pathlib import Path
import math as m,runpy,hashlib,os,sys,platform
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
here=Path(__file__).parent
famil=runpy.run_path(str(here/'family.py'))
rb=runpy.run_path(str(here/'witness.py'))['rb']
def K(d):return d/m.tan(m.pi/(4*d))
def A(b,d):
 if not b:return d*d
 if b==1:return 0
 return d*m.sqrt(b*(1-b))/m.tan(m.asin(m.sqrt(b))/d)
def opt(d):
 f=lambda b:b+A(b,d)+A(1-b,d-1)
 x,y=0,.5
 for _ in range(80):
  u=(2*x+y)/3
  v=(x+2*y)/3
  if f(u)<f(v):x=u
  else:y=v
 return max((f(b),b)for b in (0,(x+y)/2,.5))
def W(d,M,u):
 x,y=0,m.pi/d
 for _ in range(90):
  th=(x+y)/2;c=m.cos(th)
  a=M+u*c/(1+c); b=-u/(1+c)
  h=b/(a+m.sqrt(a*a-b*b))
  if d*th-2*m.atan(h*m.sin(th)/(1+h*c))>m.pi/2:y=th
  else:x=th
 first=M*(d-2*h*(c+h)/(1+2*h*c+h*h))/m.tan(th/2)
 delta=m.tan(th/2)**2
 z=m.sqrt((M+u)/(M-u*delta))
 second=M*(d-1+z*(1+delta)/(1+z*z*delta))/m.sqrt(delta)
 assert abs(first/second-1)<1e-12
 return first
def output(n,d):
 sigma,b=opt(d)
 kd=K(d)
 def branch(r):
  v,h,k,F,w=map(float,famil['params'](n,r))
  C,L=60-k,60-h
  before=(F*kd+r*K(d-1)+12*sigma)/w
  full=((F+r)*kd+12*sigma)/w
  weighted=((F-C-L)*kd+W(d,C+r,-r)+(W(d,L,r)+L*kd+r)/2+12*sigma)/w
  return before,full,weighted
 before=max(branch(r)[0]for r in (0,12))
 small=branch(rb(d)[0])[1] if d<=16 else 0
 large=branch(12)[2] if d>=8 else 0
 after=max(small,large)
 assert after>before
 up=139/145 if n==189 else 539/563
 print(n,d,*['%.11g'%x for x in (b,sigma,before/kd,small/kd,large/kd,after/kd,after,after-before,d*(up-after/kd))])
def main():
 print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
 print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 for n in (189,188):
  _,h,k,F,w=map(float,famil['params'](n,12))
  C,L=60-k,60-h
  M=C+12
  print('N, previous and new 1/D coefficients',n,36/w,(12+2*(M-m.sqrt(M*C))-(m.sqrt(L*(L+12))-L))/w)
  print('N D b sigma old/K small/K weighted/K new/K new new-old D*(limit-new/K)')
  for d in [*range(2,18),20,25,30,40,50,100,1000]:output(n,d)
if __name__=='__main__':main()
