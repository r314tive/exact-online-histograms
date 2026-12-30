"""Rational Bernstein certificates on [0,1] for the small-degree extra mass."""
from fractions import Fraction as Q
import hashlib,os,sys,platform
from pathlib import Path
from math import comb
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
def rb(d):
 if d==2:return Q(33,5),Q(321,20)
 if d&1:
  r=Q(53,2*d*d)if d==3 else Q(28,d*d)
  return r,2*r
 return Q(217,10*d*d),Q(58,d*d)
def cheb(d,c):
 p,u=Q(1),c
 for _ in range(d):p,u=u,2*c*u-p
 return p
def bracket(d):
 a,b=1-Q(2,d*d),Q(1)
 for _ in range(84):
  c=(a+b)/2
  if cheb(d,c)<0:a=c
  else:b=c
 assert cheb(d,a)<0<cheb(d,b)
 return a,b
def prod(x,y):
 a=[Q()]*(len(x)+len(y)-1)
 for i,u in enumerate(x):
  for j,v in enumerate(y):a[i+j]+=u*v
 return a
def scale(a,x):return [a*z for z in x]
def sub(x,y):
 return [(x[i] if i<len(x)else Q())-(y[i]if i<len(y)else Q())for i in range(max(len(x),len(y)))]
def fg(d,c):
 # G=(1-T_d(x))/(2(1-x)) obeys G_{j+1}=1+2xG_j-G_{j-1}
 x=[c,-1-c]
 g,h=[Q()],[Q(1,2)]
 for j in range(d):g,h=h,sub(sub([Q(1)],g),scale(-2,prod(x,h)))
 return prod(sub([Q(1)],x),g),g
def certify(poly,eps):
 n=len(poly)-1
 b=[sum(poly[i]*comb(k,i)/comb(n,i)for i in range(k+1))-eps for k in range(n+1)]
 stack=[(b,0)]
 count=0
 while stack:
  b,depth=stack.pop()
  if min(b)>=0:
   count+=1
   continue
  assert depth<28 and min(b[0],b[-1])>=0,('negative margin or exhausted depth',depth,b[0],b[-1])
  left=[b[0]];right=[b[-1]]
  while len(b)>1:
   b=[(v+w)/2 for v,w in zip(b,b[1:])]
   left.append(b[0]);right.append(b[-1])
  stack.extend([(left,depth+1),(right[::-1],depth+1)])
 return count
def check(d):
 r,b=rb(d)
 c,hi=bracket(d)
 f,g=fg(d,c)
 u=sub([Q(1)],f)
 S=scale(b,[Q(),*g])
 eps=(hi-c)*((72*d*d+b*d**4)/2)
 assert b*d*d/2<=33 and b<=17 and r<=7
 assert b/(1+c)<(10 if d==2 else 4 if d==3 else Q(21,10))
 # smallest allowed constants, since all other cases add a nonnegative multiple of 1-f or f
 C,L=Q(57),Q(109,2)
 if d%2:
  polys=[sub(sub([C+12,-Q(12)],scale(C+r,u)),[]),
         sub(sub([L,Q(12)],scale(L,f)),S)]
 else:
  polys=[sub(sub([C+12,-Q(12)],scale(C,f)),S),
         sub([L],sub(scale(L+r,f),S)),
         sub([L,Q(12)],scale(L+r,u))]
 print(d,r,b,'Bernstein leaves',*[certify(p,eps)for p in polys],flush=True)
if __name__=='__main__':
 print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
 print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 for d in range(2,17):check(d)
