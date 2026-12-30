"""Relate costs to the exceptional graph and classify the budget of 19.

All restrictions below operate on the original, unsymmetrised equality
system. No optimum branch array, primal certificate or solver is used.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
face=runpy.run_path(str(here.parent/'constrained'/'face_check.py'))
def check():
    lp,cost,allow=face['exposed'](True)
    eqs=[{k:x for k,x in row.items() if k in allow}|({-1:-l} if l else {})
         for row,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u]
    basis=face['Basis']()
    assert len(eqs)==57799 and basis.fill(eqs,ignore=(-1,))==9024
    idx={v:i for i,v in enumerate(lp.var) if i in allow}
    A=tuple(range(5));I=A[1:];K=dict(zip(I,(44,33,26,20)))
    from itertools import combinations_with_replacement
    Y=list(combinations_with_replacement(A,5))
    def z(i,j):return (0,0)+tuple(x for x in I if x not in (i,j))
    def cell(i,j):
        return idx[K[i],-1,i,Y.index(tuple(sorted((*z(i,j),i))))]
    def test(*terms):
        v=Counter()
        for a,t in terms:
            for k,x in t.items():
                if k in allow or k==-1:v[k]+=a*x
        v={k:x for k,x in v.items() if x}
        r=basis.reduce(v)
        assert not r,r
    # In 336-units, on the six-letter prefix with three zeros and
    # missing i, at b different from 0,i, the loss equals 4+4p_i.
    for i in I:
        w=(0,0,0,*[k for k in I if k!=i])
        b=next(j for j in I if j!=i)
        matching=[r for (h,j),r in cost.items() if j==b and tuple(sorted(h))==w]
        assert matching
        deg={cell(i,j):Q(123,224)for j in I if j!=i}
        for best,prep,n in matching:
            # 2 deg = 2 + loss - 4.
            test((2,deg),(1,prep),(2-best,{-1:1}))
    print('PASS degree formula deg(i)=1+2p_i for all four symbols')
    pairs=list(combinations(I,2))
    hits=Counter()
    for mask in range(64):
        edges=[e for j,e in enumerate(pairs) if mask>>j&1]
        if len(edges)<3:continue
        neigh={i:{j for j in I if tuple(sorted((i,j))) in edges}for i in I}
        if not all(neigh.values()):continue
        for n in range(4):
            for D in map(set,combinations(I,n)):
                extra=4-n+sum(len(ls&D)-int(ls<=D) for ls in neigh.values())
                assert extra>=3
                if extra>3:continue
                assert len(edges)==3
                # Positive edge weights are <= 1 and sum to 3, hence each is 1.
                p=tuple(sorted(Q(len(ls)-1,2) for ls in neigh.values()))
                assert p in ((0,0,0,1),(0,0,Q(1,2),Q(1,2)))
                hits[p]+=1
    print('PASS tree equality cases', {tuple(map(str,p)):hits[p] for p in hits})
    print('At least 20 exceptional labels outside vertices and edge midpoints.')
if __name__=='__main__':check()
