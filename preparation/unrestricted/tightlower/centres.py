"""Finite case census for the shorter centre-counting proof.
No discretization of probabilities or directions. No external files.
Run with: python3 -IBS centres.py
"""
from collections import Counter
from itertools import combinations, permutations, product
if not __debug__:raise SystemExit('Run with assertions enabled')
V=frozenset('1234')
def e(i,j):return frozenset((i,j))
def clq(q):return {e(i,j) for i,j in combinations(q,2)}
def power(s):
    for k in range(len(s)+1):
        for x in combinations(s,k): yield frozenset(x)
def has_triangle(a,eligible):
    return any({j,k}<=eligible and {(i,j),(i,k),(k,j),(j,k)}<=a
               for i,j,k in permutations(V,3))
edges=clq(V)
allpairs=list(permutations(V,2))
c=Counter(); covered=Counter(); accounting=Counter()
for dims in product(range(3,7),repeat=4):
    b=dims.count(3); t=b+dims.count(4)
    assert 130+5*b+sum(x for x in dims if x>=4)+23+6+t==179+b+dims.count(6)
    accounting[b,t]+=1
print('PASS rank accounting',sum(accounting.values()),'ordered dimension patterns')
for K in power(V):
    b=4-len(K)
    for z in range(6-b):
        for D in range(6-b-z):
            if not K:
                assert b==4 and D+z<=1
                c['no source, one ray or one physical dimension insufficient']+=1
                continue
            if D<2:continue
            if D==2:
                if z<2:continue
                if b:
                    assert len(K)==3 and z==2 and len(clq(K))>2
                    c['two stars miss an active pair']+=1; continue
                if z==2:continue  # two nonnegative rays, four sources give 1 in W
                assert z==3
                for ax in combinations(edges,2):
                    if any(not any(j in a for a in ax) for j in V):continue
                    assert not ax[0]&ax[1]
                    c['matching, D=2']+=1
                continue
            assert b+z<=2
            # 1 in W. Each populated centre has at least one off-axis edge.
            for A in power(edges):
                for C in power(V):
                    M=V-C; r=len(C)
                    if len(A)+r>D or not clq(M)<=A:continue
                    if any(all(e(i,j) in A for j in V-{i}) for i in C):continue
                    if not z and any(e(i,j) not in A for i in K for j in M-{i}):continue
                    covered[b,z,r]+=1
                    assert r
                    if r==1:
                        h=next(iter(C))
                        assert len(A)==3 and D==4
                        if h in K:
                            assert not any(h in a for a in A)
                            c['only centre active, row g vanishes']+=1
                        else:
                            assert (b,z)==(1,0) and K==M
                            c['one centre, inactive rank gain']+=1
                    elif r==2:
                        if not z:
                            assert K==M and A==clq(M) and b==2 and D==3
                            c['two centres, inactive rank gain']+=1
                            continue
                        assert clq(M)<=A and len(A)<=2
                        if clq(C)<=A:
                            assert (b,z,D)==(0,1,4) and A==clq(M)|clq(C)
                            c['matching, D=4']+=1;continue
                        for nonlines in power(C):
                            if len(nonlines)>D-2-len(A):continue
                            assert any(a in K and d not in nonlines
                                       and all(e(a,j) not in A for j in M)
                                       and any(e(d,j) not in A for j in M)
                                       for a,d in permutations(C))
                            c['two centres, G cannot use an isolated edge']+=1
                    elif r==3:
                        assert z and len(A)<=1
                        d=next(iter(M))
                        for more in power(C):
                            if len(more)>D-3-len(A):continue
                            simple=C-more
                            valid={i for i in K&simple if e(i,d) not in A}
                            if z==2:assert valid==C and not A
                            assert any(e(i,j) not in A for i,j in combinations(valid,2))
                            c['three centres, shared external q impossible']+=1
                    else:
                        assert r==4 and D>=4 and len(A)<=1
                        if not z:
                            a={(i,j)for i,j in allpairs if i in K and e(i,j) not in A}
                            for bad in power(C):
                                if len(bad)>D-r-len(A): continue
                                assert has_triangle(a,C-bad)
                                c['triangle, no external edge label']+=1
                        else:
                            assert z==1 and D==4 and K==V and not A
                            for q in power(V):
                                for users in power(V-q):
                                    if users==V:continue
                                    a={(i,j)for i,j in allpairs if i not in users or j not in q}
                                    assert any(i not in users and {(i,j),(i,k),(k,j),(j,k)}<=a
                                               for i,j,k in permutations(K,3))
                                    c['triangle with external edge label']+=1
print('pre-census by (inactive count,z,centres)',sorted(covered.items()))
for case,ct in sorted(c.items()):print(case,ct)
assert len(c)==11
print('PASS all small dimensions classified, including nonempty inactive sets, multi-dimensional centres, incidental axes and independent kappas')
