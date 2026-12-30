from itertools import product,combinations,permutations
from math import comb,prod
def orbit(D):
 V=[(i,j,D-i-j) for i in range(D+1) for j in range(D-i+1)]
 for S in combinations(V,3):
  if any(tuple(sorted(tuple(v[i] for i in p) for v in S))<S for p in permutations(range(3))):continue
  if any(all(v[j] for v in S) for j in range(3)):continue
  if any(all(any(0<=q[j]<v[j] for j in range(3)) for v in S) for i in range(-1,D+3) for j in range(-1,D+2-i) for q in [(i,j,D-i-j)] if -1 in q):continue
  if any(all(max(u[j],v[j])>=w[j] for j in range(3)) for u,v,w in ((S[i],S[(i+1)%3],S[(i+2)%3]) for i in range(3))):continue
  yield S
if __name__=="__main__":
 for D in (4,5,6):
  for S in orbit(D):print(D,S)
