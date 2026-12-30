"""Equivalent coordinates over the original integer rows, independent rank audit."""
from itertools import combinations_with_replacement
from math import prod
exec(open('verify16.py').read().rsplit("if __name__",1)[0])
A=[2,2,3,2,7];B=[7,3,2,3,1]
T=[180607,139792,174547,145631,359423]
pairs=list(combinations_with_replacement(range(5),2))
P=[rot(X,i) for i in range(5) for X in (A,B)]
M=[[X[i]*X[j] for i,j in pairs] for X in P]
print('rows',P)
u=kernel(A,B,T)
for Y in P:
 X=div(Y,T)
 assert conv(T,X)==Y
 for i in range(5):
  U=X[i:]+X[:i]
  assert U[4]*U[2]+sum(x*y for x,y in zip(basis(U),u))==0
print('All 50 rational evaluations and ten chart inversions passed.')
for p in (1013,1019,1021):
 assert rank_mod(M,p)==10
 # Independent elimination over F_p on Y-pairs.
 D=[[x%p for x in r] for r in M]; pivots=[]
 for j in range(len(pairs)):
  i=len(pivots)
  k=next((k for k in range(i,len(D)) if D[k][j]),None)
  if k is None:continue
  pivots.append(j)
  D[i],D[k]=D[k],D[i]
  D[i]=[x*pow(D[i][j],-1,p)%p for x in D[i]]
  for k in range(len(D)):
   if k==i:continue
   D[k]=[(x-D[k][j]*y)%p for x,y in zip(D[k],D[i])]
 assert len(pivots)==10
 cubs=list(combinations_with_replacement(range(5),3))
 rows=[]
 for free in set(range(15))-set(pivots):
  v=[0]*15;v[free]=1
  for k,j in enumerate(pivots):v[j]=-D[k][free]%p
  assert all(sum(x*y for x,y in zip(r,v))%p==0 for r in M)
  for t in range(5):
   row=[0]*35
   for (k,l),w in zip(pairs,v):row[cubs.index(tuple(sorted((k,l,t))))]+=w
   rows.append(row)
 assert rank_mod(rows,p)==25
 print('Independent original-chart check',p,'quadratic rank 10, cubic product rank 25')
print('PASS')
