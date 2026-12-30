"""Finite premises for the optional 187 refinement with full price 21.
Earlier rank bounds are mathematical inputs. Run using python3 -IBS width187.py.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('triangle.py'))).items() if not k.startswith('__')})
assert all(r[0] in K0|K1 for r in branches if all_F(r)&V)
assert all(not (all_F((k,b))&V) for k in K0 for b in I)
assert all(set(r)&K0 for r in mu.values() if set(r)&K1)
print('PASS all V carriers confined to K and K+1, forbidden at K with nonzero b. K+1 entails some K.')
for i in I:
    for t in V:
        eq(*[(1,prep((k,i),t))for k in K0],(-Q(336,41)*int(i in t),one))
    for j in I:
        if j==i:continue
        eq((alpha,prep(M[j],v(i,j))),(-beta,prep(H[i],v(i,j))),(-beta,prep(G[i],v(i,j))))
    eq((beta,prep(G[i],U[i])),(beta,skip(G[i],(0,*U[i]))),(-3,one),
        *[(beta,prep(G[i],v(i,j)))for j in I if j!=i])
    # Sums of preparations entering the slack at nonzero centre i in block j.
    for j in I:
        if j==i:continue
        r=(K[i]+1,j)
        r2=(K[i]+2,j)
        s=({1:153,2:113,3:110,4:108}[i],j)
        ts=[tuple(sorted((0,j,j,z)))for z in I if z not in (i,j)]
        eq((1,prep(G[i],U[i])),(-Q(112,69),one),(-1,skip(r,tuple(sorted((j,*U[i]))))),(-1,prep(r,U[i])),
           *[(-Q(5,46),prep(s,t))for t in ts],*[(Q(15,46),prep(r2,t))for t in ts])
print('PASS K sums, reversed M = H + Q in scaled units, Q sums and 12 slack identities')
# Ordinary, kernel and local witnesses
Z0=[(133,170),(135,174),(137,176),(139,177)]
Z1=[[None,65,62,60],[88,None,71,69],[92,79,None,73],[94,81,76,None]]
ordinary={(22,4),(75,-1),(75,0)}|{(75,i)for i in I}|{(132+2*i,-1) for i in I}|{(132+2*i,j)for i,j in permutations(I,2)}
ordinary|={(k,i) for i,k in K.items()}
locals0=set()
for i in I:
    for t in set(A)-{i}:
        z=Z0[i-1] if t==0 else (Z1[i-1][t-1],Z1[i-1][t-1]+1)
        ordinary|={(s,t)for s in z}
        locals0|={(s,-1)for s in z}
    for j in set(I)-{i}:
        locals0|={(K[j]+b,i)for b in (0,2,3,4,5)}
assert len(ordinary)==59
assert all(s not in K1 and (s not in K0 or t in I) for s,t in ordinary|locals0)
assert len(locals0)==92
print('PASS 59 ordinary, 68 local F and M, and 24 C constituents have no removed column.')
