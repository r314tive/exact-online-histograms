exec(open('box.py').read().split("def test")[0])
exec(open('edge.py').read().split('def arrays')[0].split('exec(')[-1].split(')\n',1)[-1])
from fractions import Fraction as F
def sign(x):return (x>0)-(x<0)
exec("def val"+open("edge.py").read().split("def val")[1].split("if __name__")[0])
def lines(D,C,X,Y,R,Z,a,axis,sg,strict=True):
 assert D==4
 (u,v),=R
 def U(x): return prod(x-r for r in X)
 def V(y): return prod(y-r for r in Y)
 def P(x,y):
  return U(x)*(a[0]+y*a[1])+V(y)*(a[2]+y*a[3])+a[4]*prod(x-r for r in X if r!=u)*prod(y-r for r in Y if r!=v)
 def df(A,t):return prod(t-r for r in A if t!=r)
 def limit(i,j,e):
  x,y=(i,j) if axis==0 else (j,i)
  if P(x,y):return sign(P(x,y)*(x-C)*df((X,Y)[axis],i)*e)
  L=F(a[0]+y*a[1],x-C)
  H=F(a[2]+y*a[3],x-C)
  if y==v:L+=F(a[4]*df(Y,v),(x-u)*(x-C))
  if x==u:H+=F(a[4]*df(X,u),(y-v)*(x-C))
  return (L,H*sg) if axis==0 else (H,L*sg)
 def cap(A,i):
  if i<0 or i>1:return 1e5
  return max(abs(prod(A[i]+(A[i+1]-A[i])*t/32-x for x in A)) for t in range(1,32))
 A,B=(X,Y) if axis==0 else (Y,X)
 Pth=[]
 for i,j in product(range(2),range(3)):
  d=sg*(-1)**(i-j);k=j if d>0 else j-1
  if sg and cap(B,k)<cap(A,i)-1e-5 and strict:continue
  if axis==0 and A[i]<C<A[i+1]:continue
  if axis==1 and (B[j]+d-C)*(B[j]-C)<0:continue
  if axis==1 and d and (B[j]-C)*d<0 and cap(A,i)>=abs(U(C)):continue
  if not strict:pass
  elif A[i+1]+B[j]>D+2:continue
  elif d>0 and A[i+1]+B[j]>=D+2:continue
  elif d<0 and B[j]==0 and cap(A,i)>abs(prod(-1-z for z in B)):continue
  l,r=limit(A[i],B[j],1),limit(A[i+1],B[j],-1)
  if l!=r:Pth.append((l,r,i,j))
 return Pth
if __name__=="__main__":
 for strict in (True,False):
  best=0
  for data in enum(4):
   p=[lines(*data,axis,s,strict) for axis in (0,1) for s in (-1,1)]
   count=sum(covers(P,t) for P in p for t in (.01,.2,.4,.7,.99,1))
   if count>best:print(strict,count,data,flush=True);best=count
   if count!=24:continue
   if not all(covers(lines(*data,axis,0,strict),0) for axis in (0,1)):continue
   if all(allcover(P) for P in p):
    print("OK",strict,data,p,flush=True)
    break
