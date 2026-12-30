"""Extra finite premises for d Lp >= 5/3. No attaining machines loaded.
Take the prior price-14 and strict190 arguments as inputs, not checked here.
"""
from pathlib import Path
import runpy, os, sys, platform
if not __debug__:raise SystemExit('use python3 -IBS lower.py')
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'joint188'/'lower.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
for i,j,k in permutations(I,3):
    v=V(i,j)
    zi=R(i,j)
    zj=R(j,i)
    y=word(*v,k)
    n=(K[i],0)
    # This observation is a single read term on every shared D_i.
    assert y!=skip(i) and k in v and y.count(k)==2
    assert (-1,y) not in sp[n]
    eq((beta,P(zi,v)),(-beta,P(Qb(i),v)))
    # Full residual mass and orientation at k. At e_i it goes to V(i,k).
    assert tags(zi,k)<= {V(i,l) for l in notin(i)}
    eq(*[(beta,F(zi,k,V(i,l)))for l in notin(i)],(-2,unit))
    eq((beta,F(zi,k,V(i,k))),(-alpha,F(M(i),i,V(i,k))))
    # The complementary orientation on edge (i,j) sums to 2 x_ij.
    # At e_j the other term vanishes by the preceding argument with i,j swapped.
    eq((beta,F(zi,k,v)),(beta,F(zj,k,v)),(-alpha,F(M(i),i,v)))
    for b in notin(i):
        eq((beta,F(zi,k,v)),(-beta,F(R(i,b),k,v)))
    eq((beta,F(zi,k,v)),(-alpha,F(n,k,v)))
print('PASS 24 ordered triples: repeated-letter observation, edge orientation, support and equalities')
print('Analytic: strict190 gives one i with each of four A_i>=2. Some j has u_ij(e_i)<=1/3.')
print('At that (i,j) and either admissible k, d_i times the event rise from e_i to e_j is >= 2-1/3.')
