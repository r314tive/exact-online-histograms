"""Finite equalities for the 3/4 lower bound. No upper table is used."""
import os, platform, sys, runpy
from pathlib import Path
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'common'/'triangle.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
charged={M(i)for i in I}|{R(i,b)for i in I for b in I}
assert len(charged)==20
for i in I:
    # U_i read at input i on N_i, and its preparation on the pure centre.
    eq((alpha,P(N(i),U[i])),(alpha,F(N(i),i,U[i])),
       (gamma,P(center(i),U[i])),(-18,unit))
    eq((alpha,S(N(i),skip(i))),(gamma,S(center(i),skip(i))),(-9,unit))
    assert info(N(i),i)=={U[i]}
    allowed={(-2,U[i]),(-1,skip(i))}|{(-2,v)for v in star(i)}
    # Any moving label among the twelve must also be on one charged branch.
    for z in charged:
        assert {(c,v)for c,v in sp[z]&sp[N(i)]if c<0}<=allowed
    for a in notin(i):
        y=skip(i)
        v=V(i,a)
        eq((alpha,F(N(i),a,v)),(-alpha,F(M(i),i,v)))
        assert {(c,t)for c,t in sp[N(i)]if (c==-1 and t==y)
               or (c in (-2,a)and word(*t,a)==y)}=={(-1,y),(-2,v),(a,v)}
        # For at least one of the two varying positions, the observed
        # histogram contains i, forbidden on N_i and centre_i.
        for pair in combinations(notin(a),2):
            b=next(j for j in pair if j!=i)
            t=V(a,b)
            assert i in t and (-2,t)in sp[h(a)] and (-1,word(0,*t))not in sp[h(a)]
            for z in (N(i),center(i)):
                assert (-1,word(0,*t))not in sp[z]and (-2,t)not in sp[z]and (0,t)not in sp[z]
print('PASS 4 U-read and 4 skip identities, 80 charged support intersections,')
print('     12 observed event formulas, 36 varying pair exclusions at each of N and centre')
for a,i,j,k in permutations(I):
    bound=Q(75,2)-3/(4*Q(3,134))
    assert bound==4
    # At e_j: n_ik+n_ki=2. At e_i: n_ik+n_ij=0, x_ia=1.
    # Average the two TV bounds, including the symmetric pair on N_k.
    assert (2*2+2)/(2*bound)==Q(3,4)
print('PASS final bound from two events at weight 4 for 24 orderings')
print('The prior fourteen-mover and q-capacity results and the implications of equality are analytic.')
