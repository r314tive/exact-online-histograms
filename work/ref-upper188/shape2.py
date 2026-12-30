"""Incidence enumeration on four vertices. All quantities are dimensions or supports."""
from pathlib import Path
src=(Path(__file__).resolve().parents[1]/'double188/incidence.py').read_text()
src=src[:src.index('for z in range(7):')]
src=src.replace('for y in range(1+bool(C[r])):', 'for y in [0]:').replace('if not y and any((i,r)not in miss for i in T):return \'y\'', 'if not C[r] and any((i,r)not in miss and edge(i,r)not in A for i in T):return "r"')
exec(src)
for z in range(7):
    n=0
    count=Counter()
    for A,C,y in shapes(z):
        n+=1
        for ext in combinations_with_replacement(options,z):
            possible={(i,j)for s in ext for i in s for j in I-s}
            for miss in subsets(possible):
                result=test(A,C,y,ext,miss)
                if result!='survives':continue
                count[(len(A),len([e for e in A if e<=T]),C[0],tuple(sorted(C[1:])))] +=1
                assert len(A)+sum(C)+z==6
                assert len(A)==6 or len([e for e in A if e<=T])<=1
                for j in T:
                    if not C[j]:continue
                    assert any(edge(j,i)not in A for i in T-{j})
                    if C[j]==1:continue
                    assert C[j]==2 and not A and z==1
                    # If a kappa coefficient of source r survives at j,
                    # the two lifts with sources outside {r,j} lie on one line there.
                    assert any(all(t not in e for e in ext) and
                        C[i]==1 and (t,j)not in miss and (t,i)not in miss and
                        (i,j)not in miss and (j,i)not in miss
                        for i,t in permutations(T-{j}))
    print('z',z,'shapes',n,'profiles',sum(count.values()),dict(count))
print('PASS saturation, axis alternatives and exclusion tests for kappa from source r')
