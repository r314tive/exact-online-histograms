exec(open('filter8.py').read().rsplit("if __name__",1)[0])
exec('def det'+open('verify_lower.py').read().split('def det')[1].split('def interpolate')[0])
def ninth(S,R,A,C,l):
 a,b,c=l
 K=[i for i in T if i not in S and i not in LL[l]]
 T0=(42,(-42*a-c)//b) if b else (-c,42)
 Z=[cal(4,(*T0,5-sum(T0)),q) for q in R]
 W=small([sum(t*z[j] for t,z in zip(Z,A)) for j in range(3)])
 if not W:return None
 B=[]
 for w in [(1,0,0),(0,1,0),(0,0,1)]:
  v=small(cross(w,W))
  if v and v not in B:B.append(v)
 U=[(dot(z,B[0]),dot(z,B[1])) for z in A]
 def vals(m):
  rr=[]
  for t in (61,62):
   P=[polar(q,t,m) for q in R]
   X,Y=([sum(z[j]*p[r] for z,p in zip(U,P)) for r in range(5)] for j in (0,1))
   d=F(-a*t-c,b-m*a)
   assert not at(X,d) and not at(Y,d)
   X,Y=[div(Z,d) for Z in (X,Y)]
   r=res(X,Y)
   rr.append(F(r,prod(t-V[i][0]-m*V[i][1] for i in K)))
  if rr[0]==rr[1]:return None
  return 61-rr[0]/(rr[1]-rr[0])
 u=vals(7);v=vals(8)
 if u is None or v is None:return "inf"
 y=v-u;x=u-7*y
 if min(x,y,5-x-y)<=-1:return "out"
 if any(x==V[i][0] and y==V[i][1] for i in K):return "base"
 if a*x+b*y+c==0:return "line"
 return str((x,y))
if __name__=="__main__":
 for j,(S,R,A,C) in enumerate(candidates3('filter8.log')):
  n=[l for l,m0 in masks.items() if (C&m0).bit_count()==4]
  print(j,*[ninth(S,R,A,C,l) for l in n])
