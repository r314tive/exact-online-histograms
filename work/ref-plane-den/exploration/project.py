exec(open('resultant.py').read().rsplit("if __name__",1)[0])
def square(D,a,b,c,pure,t,j):
 d=D-1
 # known degree D in v by padding
 def vals(v):
  x,y,z=[(t,v,D-t-v),(v,t,D-t-v),(v,D-t-v,t)][j]
  p=lambda x:prod(x-i for i in range(d))
  X,Y,Z=p(x)*y,p(y)*z,p(z)*(z-d if pure else x)
  return Y*a-X*b,Z*a-X*c
 P,Q=[interpolate(list(w)) for w in zip(*(vals(v) for v in range(D+1)))]
 return P,Q
def proj(D,a,b,c,pure,j):
 T=[square(D,a,b,c,pure,t,j) for t in range(D*D+4)]
 A,B=[max(map(len,u)) for u in zip(*T)]
 Y=[res(P+[0]*(A-len(P)),Q+[0]*(B-len(Q))) for P,Q in T]
 R=interpolate(Y)
 assert len(R)<=D*D+1 and R
 for t in range(-1,D+3):
  n=0
  while not at(R,t):
   n+=1;R=div(R,t)
 p=reduce(gcd,R)
 R=[x//p for x in R]
 if not has(R,[],D+2):return []
 def roots(R,x,y,m):
  if not has(R,[],0):return []
  if m<=0:return [(x,y)]
  mid=(x+y)/2
  return roots(interpolate([at(R,k-1)*2**(len(R)-1) if False else sum(v*(k-1)**i*(2**(len(R)-1-i)) for i,v in enumerate(R)) for k in range(len(R))]),x,mid,m-1)+roots(interpolate([sum(v*k**i*(2**(len(R)-1-i)) for i,v in enumerate(R)) for k in range(len(R))]),mid,y,m-1)
 # initial substitution t -> -1+(t+1)*(D+3)
 S=interpolate([at(R,(k+1)*(D+3)-1) for k in range(len(R))])
 # left transformed interval sent as t_new->(t_new-1)/2; right -> t_new/2 
 return roots(S,-1,D+2,8)
if __name__=="__main__":
 for arg in ((8,12,-1,14,False),(8,7,6,1,True),(8,100,1,-1,True)):
  print(arg,[proj(*arg,j) for j in range(3)])
