exec(open('bool_edges.py').read().split('if __name__')[0])
from itertools import product,combinations
def getCandidates(K):
 xrows=[(bits(k),j) for k in range(32) for j in range(3) if H(bits(k))+j*L(bits(k))==0]
 candidates=[]
 for C in product(range(K+1),repeat=6):
  off=C[0]; A=[u-off for u in C[1:]]
  if not any(A):continue
  t=[off+sum(a*v for a,v in zip(A,x)) for x,j in xrows if j==0]
  if min(t)<0 or max(t)>K:continue
  for alpha in range(-K,K+1):
   vals=[off+sum(a*v for a,v in zip(A,x))+alpha*j for x,j in xrows]
   if all(0<=v<=K-j for v,(_,j) in zip(vals,xrows)):candidates.append((tuple([off]+A+[alpha]),tuple(vals)))
 return candidates
def rank(rows):
 rows=[list(r) for r in rows]; n=len(rows);i=0
 for j in range(len(rows[0])):
  for k in range(i,n):
   if rows[k][j]:break
  else:continue
  rows[i],rows[k]=rows[k],rows[i]
  for k in range(i+1,n):
   if rows[k][j]: rows[k]=[r*rows[i][j]-s*rows[k][j] for r,s in zip(rows[k],rows[i])]
  i+=1
  if i==n:break
 return i
def solve(K):
 c=getCandidates(K);print("candidates",len(c))
 target=tuple([K]*15+[K-1]*6+[K-2])
 rows=[(bits(k),j) for k in range(32) for j in range(3) if H(bits(k))+j*L(bits(k))==0]
 target=tuple(K-j for x,j in rows)
 def rec(i,left,forms,avail):
  if i==5:
   for j in avail:
    f,v=c[j]
    if v==left:
     print("found",forms+[f]);return True
   return False
  for ii,j in enumerate(avail):
   f,v=c[j]
   if rank([a[1:6] for a in forms+[f]])!=i+1:continue
   new=tuple(l-a for l,a in zip(left,v))
   rest=[h for h in avail[ii+1:] if all(a<=b for a,b in zip(c[h][1],new))]
   if len(rest)<5-i:continue
   if rec(i+1,new,forms+[f],rest):return True
  return False
 print("solution",rec(0,target,[],list(range(len(c)))))
solve(3)
