exec(open('lower.py').read().rsplit("if __name__",1)[0])
def det(B):
 d=len(B);p=1;s=1
 Z=[row[:] for row in B]
 for i in range(d):
  for j in range(i,d):
   if Z[j][i]:break
  else:return 0
  if i!=j:s=-s;Z[i],Z[j]=Z[j],Z[i]
  for k in range(i+1,d):
   for j in range(i+1,d):
    u=Z[k][j]*Z[i][i]-Z[i][j]*Z[k][i]
    assert u%p==0
    Z[k][j]=u//p
  p=Z[i][i]
 return s*p
def res(A,B):
 m=len(A)-1;n=len(B)-1
 return det([[0]*i+A+[0]*(n-1-i) for i in range(n)]+[[0]*i+B+[0]*(m-1-i) for i in range(m)])
def interpolate(y):
 y=y[:];q=[1];g=[0]*len(y);j=0;d=1
 while y:
  assert y[0]%d==0
  for i,t in enumerate(q):g[i]+=t*(y[0]//d)
  y=[b-a for a,b in zip(y,y[1:])]; q=mul(q,j);j+=1;d*=j
 return trim(g)
def matrix(D,a,b,c,pure,x):
 d=D-1
 # F1=p(x)y F2=p(y)z F3=p(z)x or p(z)(z-d)
 px=prod(x-i for i in range(d))
 A=[-a*t for t in mul(pol(range(d)),D-x)]
 A[1]-=b*px
 if pure:B=[(-1)**D*a*t for t in pol(range(D-x-d,D-x+1))]
 else:B=[(-1)**d*a*x*t for t in pol(range(D-x-d+1,D-x+1))]
 B[1]-=c*px
 return A,B
def prove(D,a,b,c,pure):
 Y=[res(*matrix(D,a,b,c,pure,x)) for x in range(D*D+4)]
 R=interpolate(Y)
 assert len(R)<=D*D+1
 print("data",D,a,b,c,pure,"degree",len(R)-1)
 assert R
 for t in range(-1,D+3):
  n=0
  while not at(R,t):
   n+=1;R=div(R,t)
  if n:print("x",t,"multiplicity",n)
 p=reduce(gcd,R)
 R=[x//p for x in R]
 print("cofactor",R,"has",has(R,[],D+2))
 assert not has(R,[],D+2)
if __name__=="__main__":
 for arg in ((8,12,-1,14,False),(8,7,6,1,True)):
  try:prove(*arg)
  except AssertionError:print("NOT PROVED")
