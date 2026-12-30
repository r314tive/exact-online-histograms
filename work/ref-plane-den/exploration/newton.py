from math import log,prod
def newton(D,c,scale=10):
 def pp(X):return prod(X-i for i in range(D-1))
 def dp(X):return sum(1/(X-i) for i in range(D-1))
 pts=set()
 for ix in range(-scale,scale*(D+2)):
  for iy in range(-scale,scale*(D+1)-ix):
   x=(ix+.371)/scale;y=(iy+.321)/scale;z=D-x-y
   for t in range(24):
    if min(x,y,z)<-1:break
    u,v,w=pp(x)*y/c[0],pp(y)*z/c[1],pp(z)*x/c[2]
    if v*u<=0 or w*u<=0:break
    A=log(v/u);B=log(w/u)
    if max(abs(A),abs(B))<1e-10:
     pts.add(tuple(round(a,8) for a in (x,y,z)));break
    a=-1/z-dp(x);b=dp(y)-1/z-1/y
    f=1/x-dp(z)-dp(x);g=-dp(z)-1/y
    det=a*g-b*f
    if not det:break
    x+=(-g*A+b*B)/det;y+=(f*A-a*B)/det;z=D-x-y
 return sorted(pts)
if __name__=="__main__":
 for D,c in ((8,(12,-1,14)),(9,(13,-11,60))):
  print(D,c,newton(D,c,25))
