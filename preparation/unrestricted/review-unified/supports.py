"""Title and number checks for the support caveat in §10."""
from itertools import permutations
import platform,os,runpy
from pathlib import Path
assert __debug__
U=Path(__file__).resolve().parents[1]
env=runpy.run_path(str(U/'read-root8/premises.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
for r,t,j,k in permutations(I):
 req={(-2,V(r,j)),(-2,V(r,k))}
 assert req<=sp[Qb(t)] and req<=sp[B(t)]
 for i in notin(r):
  for branch in [Nz(i),Zz(i),Wz(i),*(R(i,l) for l in notin(i)),*((K[i],l) for l in notin(i))]:
   assert not req<=sp[branch]
  # Neither changing part requires a W_i skip. On the central altered row Y
  # support intersection with P_r^* disallows every W_i except W_r.
  assert (-1,skip(i)) not in sp[B(t)]&sp[Pz(r)]
print('PASS: Y=B_t, Q_t allow both changing preparations at the support level.')
print('PASS: N_i,Z_i,W_i,R_i*,(K_i,b) for i nonroot, b != i exclude the pair.')
print('PASS: on Y the moving pair cannot supply W_i for i != r.')
