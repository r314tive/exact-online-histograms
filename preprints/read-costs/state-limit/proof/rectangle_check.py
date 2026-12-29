"""Independent rectangle bound with labeled vertices and no symmetry reduction."""
from collections import Counter
from itertools import combinations
from math import comb
from platform import python_version, system, machine

def run(n, all_pairs=False):
    letters = frozenset(range(n))
    subsets = [frozenset(c) for size in range(n+1) for c in combinations(letters,size)]
    rows = [r for r in subsets if 1 <= len(r) <=2]
    # n vertex-incidence bits. Then n+1 blocks, one bit per row in each.
    mandatory=(1<<(n+len(rows)))-1
    def column(t, size):
        return sum(1<<(n+(t+1)*len(rows)+i) for i,r in enumerate(rows)
                   if t not in r and len(r)==size)
    singles=[column(t,1) for t in range(n)]
    pairs=[column(t,2) for t in range(n)]
    choices=[]
    for D in [frozenset()]+rows:
        for T in subsets:
            if not T or not D <= T or (not all_pairs and len(D)==2 and T!=D):
                continue
            mask=sum(1<<j for j in D)
            for i,r in enumerate(rows):
                if D<=r<=T:
                    mask|=1<<(n+i)
                    for t in letters-T:
                        mask|=1<<(n+(t+1)*len(rows)+i)
            choices.append(mask)
    assert len(choices)==2**n-1+n*(2**(n-1))+comb(n,2)*(2**(n-2) if all_pairs else 1)
    print(f"n={n} choices={len(choices)} all_pair_T={all_pairs}")
    bound=None
    for count in range(n+2):
        all_counts=Counter()
        total=0
        for rects in combinations(choices,count):
            total+=1
            cover=0
            for mask in rects:
                cover |= mask
            if (cover & mandatory)!=mandatory:
                continue
            cost=2*count+sum(max((s & ~cover).bit_count(), int(bool(p & ~cover)))
                              for s,p in zip(singles,pairs))
            all_counts[cost]+=1
        assert total==comb(len(choices),count)
        if all_counts:
            bound=min(all_counts) if bound is None else min(bound,min(all_counts))
        print(f"  d={count} subsets={total} feasible={all_counts.total()} costs={dict(sorted(all_counts.items()))}")
    assert bound is not None and bound <= 2*(n+2)
    print("minimum lower bound",bound)
    return bound

if __name__=="__main__":
    print(system(),machine(),python_version())
    assert __debug__
    for n,b in ((2,5),(3,8),(4,12)):
        assert run(n)==b
    assert run(4,True)==12
