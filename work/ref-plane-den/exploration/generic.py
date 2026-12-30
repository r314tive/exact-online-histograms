exec(open('tangent.py').read().rsplit("if __name__",1)[0])
exec(open('verify_lower.py').read().split('def mul(')[1].split('def trim')[0].split('def pol')[0][:0])
exec('def trim'+open('verify_lower.py').read().split('def trim',1)[1].split('def pieces')[0])
def candidates2():
 for l in open("tangent.log"):
  if not l.startswith("survives"):continue
  S=eval(l.split(' ',1)[1])
  C=2**21-1-sum(2**i for i in S)
  R=[V[i] for i in S];A=null(4,R)
  yield S,R,A,C
def interp(L,T0):
 B=[1];g=[0]*len(L)
 for i in range(len(L)):
  assert L[0]%factorial(i)==0
  for j,u in enumerate(B):g[j]+=u*(L[0]//factorial(i))
  L=[b-a for a,b in zip(L,L[1:])];B=mul(B,T0+i)
 return trim(g)
def reducep(G):
 d=gcd(*G)
 return [g//d for g in G] if d else []
def gc(P,Q):
 while Q:P,Q=Q,negrem(P,Q)
 return reducep(P)
Ts=tuple(range(-13,-8));m=7
J=[[polar(P,u,m) for P in V] for u in Ts]
def prep(S,R,A,C):
 K=[i for i in T if i not in S]
 pre=[[[sum(A[j][l]*J[u][i][z] for j,i in enumerate(S)) for l in range(3)] for z in range(5)] for u in range(len(Ts))]
 base=[prod(t-V[i][0]-m*V[i][1] for i in K) for t in Ts]
 return K,pre,base
def poly(pre,vv):return tuple(tuple(dot(vv,v) for v in U) for U in pre)
def common(pre,base):
 pins=[(1,0,0),(0,1,0),(0,0,1),(1,2,-3),(-4,1,5),(2,-3,1)]
 p=[poly(pre,v) for v in pins]
 H=[]
 for i,j in ((0,1),(1,2),(2,0),(3,4),(4,5),(5,3)):
  L=[bez(x,y)//b for x,y,b in zip(p[i],p[j],base)]
  H=gc(H,interp(L,Ts[0]))
  if len(H)==1:break
 return H
if __name__=="__main__":
 count=Counter();win=0
 for S,R,A,C in candidates2():
  K,pre,base=prep(S,R,A,C)
  H=common(pre,base)
  v=sum(not any(cross(*mat(A,*zip(*(G[i][p] for p in S))))) for i in K)
  n=sum((C&m0).bit_count()==4 for m0 in masks.values())
  count[(len(H)-1,v,n==0)]+=1
  if len(H)==1 and win<10:
   print("good",S,n,v);win+=1
 print(count)
