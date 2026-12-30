exec(open('boxall.py').read().rsplit("if __name__",1)[0])
from collections import Counter,defaultdict
V=pts(4)
T=tuple(range(len(V)))
L=[tuple(V.index(tuple(P[i] for i in perm)) for P in V) for perm in list(permutations(range(3)))[1:]]
def line(P,Q):
 a=P[1]-Q[1];b=Q[0]-P[0];c=-a*P[0]-b*P[1]
 d=gcd(a,b,c)
 if a<0 or (not a and b<0):d=-d
 return a//d,b//d,c//d
def lines(T):
 return {line(V[i],V[j]):tuple(k for k in T if sum(t*u for t,u in zip(l,(*V[k][:2],1)))==0) for i,j in combinations(T,2) for l in [line(V[i],V[j])]}
LL=lines(T)
masks={k:sum(2**i for i in l) for k,l in LL.items()}
long=[m for m in masks.values() if m.bit_count()>=5]
def candidates():
 for S in combinations(T,9):
  if any(tuple(sorted(l[i] for i in S))<S for l in L):continue
  C=2**21-1-sum(2**i for i in S)
  if any((C&m).bit_count()>=5 for m in long):continue
  R=[V[i] for i in S];A=null(4,R)
  if not A:continue
  yield S,R,A,C
def parts(C,a=3):
 M=[(C&m,k) for k,m in masks.items() if (C&m).bit_count()>=a]
 if a>=3:
  return [tuple(t[1] for t in s) for s in combinations(M,4) if (s[0][0]|s[1][0]|s[2][0]|s[3][0])==C]
 else:
  z=[]
  M.sort(key=lambda t:-t[0].bit_count())
  for i,t in enumerate(M):
   if t[0].bit_count()<3:break
   for j in range(i+1,len(M)):
    q=M[j]
    if q[0].bit_count()<3:break
    for k in range(j+1,len(M)):
     r=M[k]
     U=C^(t[0]|q[0]|r[0])
     if U.bit_count()>r[0].bit_count():continue
     for p in M[k+1:]:
      if not U&~p[0]:z.append((t[1],q[1],r[1],p[1]))
  return z
if __name__=="__main__":
 print(len(LL),Counter(map(len,LL.values())),flush=True)
 counts=Counter()
 for S,R,A,C in candidates():
  P=parts(C);counts[bool(P),sum((C&m).bit_count()==4 for m in masks.values())]+=1
 print(counts)
