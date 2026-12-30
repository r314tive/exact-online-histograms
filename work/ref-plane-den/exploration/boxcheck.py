exec(open('boxall.py').read().rsplit("if __name__",1)[0])
from math import sin,cos,pi,atan2
def data0():
 for j,ln in enumerate(open("boxall.log")):
  if not ln.startswith('C'):continue
  L=ln[2:].replace('] [','], [',1)
  a,c=L.split('] ',1)
  R,A=eval(a+']')
  i=int(c.split()[0])
  yield j+1,R,A,i
def evaluate(R,A,i):
 P=R[i]
 X,Y=mat(A,*zip(*(gradients(4,P,p) for p in R)))
 H=cross(X,Y);F0=dot(H,A[i])
 rows=[cross(Y,A[i]),cross(A[i],X),H]
 B=[[dot(h,t)/F0 for t in A] for h in rows]
 def f(x,y):
  V=[cal(4,P,Q,(x,y,-x-y)) for Q in R]
  return tuple(sum(u*v for u,v in zip(V,b)) for b in B)
 return f
def test(R,A,i):
 f=evaluate(R,A,i)
 P=R[i]
 T=[p for p in pts(4) if p not in R]
 if any(sum(q[t]==u for q in T)>=5 for t in range(3) for u in range(2)):print("line");return
 def val(r,k):
  t=k*pi/100
  return f(r*cos(t),r*sin(t))
 for r in (.1,.15,.2,.25,.3,.375,.45,.5,.55,.6,.65,.7):
  if max(val(r,k)[2] for k in range(200))>=0:continue
  p=[]
  for k in range(201):
   lo=0;hi=r
   for _ in range(15):
    a=(lo+hi)/2
    if val(a,k)[2]>0:lo=a
    else:hi=a
   x,y,z=val(a,k)
   p.append(atan2(y,x))
  d=sum((b-a+pi)%(2*pi)-pi for a,b in zip(p,p[1:]))/(2*pi)
  print("r",r,"winding",d)
  return
 print("no radius")
if __name__=="__main__":
 for j,R,A,i in data0():
  print(j,R[i],end=' ')
  test(R,A,i)
