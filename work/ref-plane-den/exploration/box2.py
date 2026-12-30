def test(D,X,Y,R,a):
 def U(x):return prod(x-r for r in X)
 def V(y):return prod(y-r for r in Y)
 def P(x,y):
  return sum(c*prod(x-r for r in X if r!=u)*prod(y-r for r in Y if r!=v) for c,(u,v) in zip(a,R))
 def g(x,y):return U(x),V(y)
 def partial(f,x,y):
  return (45*(f(x+1,y)-f(x-1,y))-9*(f(x+2,y)-f(x-2,y))+f(x+3,y)-f(x-3,y))//60
 for u,v in R:
  if u+v>D+1: continue
  A=partial(P,u,v); B=partial(lambda t,s:P(s,t),v,u)
  L=prod(u-r for r in X if r!=u)
  M=prod(v-r for r in Y if r!=v)
  P0=P(u,v)
  def H(x,y):return -(P(x,y)-g(x,y)[0]*A/L-g(x,y)[1]*B/M)/P0
  for r in (.25,.375,.5,.625,.75,.875):
   if 2*r>D+2-u-v: continue
   if min(H(u+x*r,v+y*r) for x,y in ((1,0),(-1,0),(0,1),(0,-1)))<=0:continue
   if min(H(u+x*r,v+y*r) for x in (-1,1) for y in (-1,1))<=0:continue
   if min(min(H(u+x*r,v+i*r/16),H(u+i*r/16,v+x*r)) for x in (-1,1) for i in range(-16,17))<=0:continue
   print("OK",D,X,Y,R,a,u,v,L,M,A,B,P0,r,flush=True)
   return True
if __name__=="__main__":
 exec(open('box.py').read().split("if __name__")[0].split("def test")[0])
 for D in (4,5):
  N=D+1;i=w=0
  for X in combinations(range(N+1),D):
   if X[0]:continue
   for Y in combinations(range(N+1),D):
    if Y[0] or Y<X:continue
    G=list(product(X,Y))
    bad=[i for i in G if sum(i)>N]
    good=[i for i in G if sum(i)<=N]
    m=(D-1)*(D-2)//2+1
    if len(bad)>m:continue
    for extra in combinations(good,m-len(bad)):
     R=tuple(sorted([*bad,*extra]))
     mat0=[[u**a*v**b for u,v in R] for a in range(D-2) for b in range(D-2-a)]
     a=solve(mat0)
     if not a or not all(a):continue
     i+=1
     if test(D,X,Y,R,a):w+=1
     if w>20:break
  print(D,i,w,flush=True)
