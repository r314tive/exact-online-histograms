"""Exact branch identities for the lower bound. No construction is loaded."""
from pathlib import Path
import os, platform, sys, runpy
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
wd=Path(__file__).resolve().parent
ctx=runpy.run_path(str(wd.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items() if not k.startswith('__')})
alpha,beta=Q(123,112),Q(69,56)
def info(z,c):
    return {v for a,v in sp[z] if a==c}
Tparts={word(0,0,0,i) for i in I}
for i in I:
    eq(*[(beta,P(Qb(i),V(i,b))) for b in notin(i)],
        (beta,P(Qb(i),U[i])),(beta,S(Qb(i),skip(i))),(-3,unit))
    eq(*[(beta,P(h(i),V(i,b))) for b in notin(i)],
        *[(beta,P(Qb(i),V(i,b))) for b in notin(i)],
        (-beta,mass(K[i]+1)),(12,unit))
    for b in notin(i):
        z,v=R(i,b),V(i,b)
        assert info(z,i)=={U[i]}
        assert all(not info(z,c)&Tparts for c in A)
        eq((beta,F(z,i,U[i])),(-2,unit))
        eq((beta,P(z,v)),(-beta,P(Qb(i),v)))
        eq((beta,F(z,b,v)),(-alpha,F(M(i),i,v)))
        eq((beta,F(z,b,v)),(-alpha,F((K[i],0),b,v)))
        eq((alpha,F(M(i),i,v)),(beta,P(h(i),v)),(beta,P(h(b),v)),
           (beta,P(Qb(i),v)),(beta,P(Qb(b),v)),(-9,unit))
        # Isolate all possible terms contributing to the observed event 0U_i.
        assert {(c,y) for c,y in sp[z] if (c==-1 and y==skip(i)) or
                (c in (-2,b) and word(*y,b)==skip(i))}=={
                    (-1,skip(i)),(-2,v),(b,v)}
print('PASS 4 row sums, 12 ordered pairs, R saturation, T exclusions, edge and observation identities')
for r,t,j,k in permutations(I):
    pair={V(r,j),V(r,k)}
    for a in (j,k):
        assert all(not pair<=info(R(a,b),-2) for b in notin(a))
    # With c_t=1 and c_j=c_k=3, the triangle leaves no slack on jk.
    # Check the final subtraction in both orientations without assuming
    # a split of the unit edge surpluses between jt and kt.
    def drop(i,b):return 2*(int(j in (i,b))-int(k in (i,b)))
    u_jt_delta=-drop(j,t) # e_j minus e_k; u_tj is zero at both
    u_jk_delta=0
    u_jr_delta=-u_jt_delta-u_jk_delta
    F_jr_delta=drop(j,r)
    dmax=Q(75,2)-3/(4*Q(3,130))
    assert dmax==5 and u_jr_delta==F_jr_delta==2
    assert (u_jr_delta+F_jr_delta)/dmax==Q(4,5)
print('PASS 24 permutations: pair exclusions and final event change 2+2 at weight 5')
print('Rank classification and equality of mover counts are mathematical inputs, not checked here.')
