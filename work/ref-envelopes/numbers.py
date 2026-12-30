"""Floating-point illustrations for envelope shifts. All optimization claims are proved in REPORT.ru.md."""
from math import sin,cos,tan,atan,asin,acos,pi,sqrt
import hashlib,sys,os,platform,runpy
from pathlib import Path
assert os.nice(0)>=15 and __debug__ and sys.flags.isolated
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
def K(d):return d/tan(pi/(4*d))
def A(d,t):
 if t==0:return d*d
 if t==1:return 0
 return d*sqrt(t*(1-t))/tan(asin(sqrt(t))/d)
def optimum(f):
 a,b=0.,.5
 for _ in range(90):
  l,r=(2*a+b)/3,(a+2*b)/3
  if f(l)<f(r):a=l
  else:b=r
 t=(a+b)/2
 return max((f(t),t),(f(.5),.5),(f(0.),0.))
def phase(d,M,u,t):
 target=2*asin(sqrt(t))
 def calc(alpha,v=None):
  if v is None:v=alpha
  z=sqrt((M+u)/(M-u*tan(alpha/2)**2))
  return (d-1)*v+2*atan(z*tan(v/2))
 a,b=0.,pi/d
 for _ in range(70):
  alpha=(a+b)/2
  if calc(alpha)<target:a=alpha
  else:b=alpha
 alpha=(a+b)/2
 z=sqrt((M+u)/(M-u*tan(alpha/2)**2))
 delta=tan(alpha/2)**2
 nu=d-1+z*(1+delta)/(1+z*z*delta)
 W=M*nu*sin(target)/tan(alpha/2)if t else 2*M*nu**2
 return alpha,W
def upper_plus(d,M,u,t):return (u+phase(d,M,u,t)[1])/2
def run(d,C,L,w,T):
 r=12
 S,x=optimum(lambda x:x+A(d,x)+A(d-1,1-x))
 W=phase(d,C+r,-r,.5)[1]
 y=lambda t:upper_plus(d,L,r,t)+L*A(d,1-t)
 Ym,eta=optimum(y)
 assert 0<eta<.5 and Ym>y(.5)
 base=T*K(d)+W+12*S
 c=(12+2*(C+r-sqrt(C*(C+r)))-(sqrt(L*(L+r))-L))/w
 print(d,'w',w,'eta',round(eta,9),'deltaY',round(Ym-y(.5),8),'B0/K',round((base+y(.5))/(w*K(d)),11),'B1/K',round((base+Ym)/(w*K(d)),11),'Dgap',round(d*(1-12/w-(base+Ym)/(w*K(d))),9),'limit',round(c,10))
 return (base+Ym)/(w*K(d)),eta
if __name__=='__main__':
 C=145/6
 print('D2 revised upper',K(2)*(1-1/(C-2+sqrt(2))),'ratio',1-1/(C-2+sqrt(2)))
 print('asymptotic upper slopes',1/C,4/(pi*C))
 for d in [8,9,10,12,16,17,20,47,100,1000,10000]:
  print('189');run(d,60-38/15,60-28/15,290,254-(60-38/15)-(60-28/15))
  print('188 former');run(d,60,57.5,281.5,128)
  print('188 new');run(d,60,58.5,282.5,128)
