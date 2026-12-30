exec(open('verify_lower.py').read().split('def matrix')[0])
def elim(R):
 D=4
 g=pol(range(D))
 H={(u,v):([w*x for x in pol(i for i in range(D) if i!=u)],pol(i for i in range(D) if i!=v)) for (u,v),w in R.items()}
 out=[]
 for x in range(D*D+1):
  P=at(g,x)
  B=[sum(at(L,x)*K[i] for L,K in H.values()) for i in range(D)]
  out.append((P,B))
 return g,out
def check(Q,a,b,c):
 g,Z=Q
 Y=[]
 for p,H in Z:
  A=[a*x for x in g]; A[0]-=b*p
  B=[a*x for x in H]; B[0]-=c*p
  Y.append(res(A,B))
 R=interpolate(Y)
 return has(R,range(4),6)
if __name__=="__main__":
 for ln in open("axfilter.log").readlines()[1:]:
  R=eval(ln);Q=elim(R)
  hit=None
  for a,b in ((1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1),(1,3),(3,1),(1,-3),(3,-1),(2,3),(3,2),(2,-3),(3,-2)):
   for c in range(-80,81):
    if not check(Q,a,b,c):
     hit=a,b,c;break
   if hit:break
  print(R,hit,flush=True)
