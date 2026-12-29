"""Labeled enumeration for the strengthened four-vertex lemma.
No first- or second-layer machines are generated. Expressions use ordinary
subsets mostly, with bit masks for the first pass through all candidates."""
from itertools import combinations
from collections import Counter
from platform import python_version, system, machine
from math import comb

def run(full):
    V=frozenset(range(4))
    subsets=[frozenset(c) for n in range(5) for c in combinations(V,n)]
    rows=[r for r in subsets if 1<=len(r)<=2]
    choices=[(D,T) for D in [frozenset()]+rows for T in subsets
             if T and D<=T and (full or len(D)<2 or D==T)]
    assert len(choices)==(71 if full else 53)
    # Mandatory bits for vertex coverage and diagonals, then all single entries.
    needed=[(frozenset({j}),g) for j in V for g in V-{j}]
    def bits(D,T):
        vs=sum(1<<j for j in D)
        rs=sum(1<<(4+j) for j,B in enumerate(rows) if D<=B<=T)
        cs=sum(1<<(14+j) for j,(B,t) in enumerate(needed) if D<=B<=T and t not in T)
        return vs|rs|cs
    must=(1<<14)-1
    masks=[bits(*z) for z in choices]
    print('choices',len(choices),'all_pair_T',full)
    for count in range(6):
        total=0
        passed=0
        marked=0
        witness_counts=Counter()
        for ids in combinations(range(len(choices)),count):
            total+=1
            cover=0
            for r in ids:
                cover|=masks[r]
            if cover&must!=must or 2*count+12-(cover>>14).bit_count()>=12:
                continue
            passed+=1
            assert count==5
            R=[choices[k] for k in ids]
            def hits(B,t):
                return sum(D<=B<=T and t not in T for D,T in R)
            sg={(j,k):hits({j},k) for j in V for k in V-{j}}
            absent=[jk for jk,m in sg.items() if not m]
            assert len(absent)<=1
            if not absent:
                empties=[T for D,T in R if not D]
                assert len(empties)==1 and len(empties[0])>=3
                assert {D for D,T in R if D}=={frozenset({j}) for j in V}
            # If none is absent, any one exemption can be chosen.
            for x,b in absent or list(sg):
                marked+=1
                found=[]
                for B in rows[4:]:
                    j,g=sorted(B)
                    if {x,b}==B or sg[j,g]!=1 or sg[g,j]!=1:
                        continue
                    if any(not D and not T&B for D,T in R):
                        continue
                    for t in V-(B|{b}):
                        if not hits(B,t):
                            found.append((j,g,t))
                assert found,(R,(x,b))
                witness_counts[len(found)]+=1
        assert total==comb(len(choices),count)
        print(f"d={count} total={total} candidates={passed} marked={marked} witnesses={dict(witness_counts)}")

if __name__=="__main__":
    assert __debug__
    print(system(),machine(),python_version())
    for full in (False,True):
        run(full)
