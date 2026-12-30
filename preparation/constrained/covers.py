"""Exact integer checks for the 6, 7, 11, 12 comparison in Section 11.

Lean treats both ranks. Here we verify the two rectangle coverings,
the cells for the set-pair argument and the weights for the refined
lower bound. Rectangle extension need only consider column types.
"""
from pathlib import Path
from itertools import product,combinations,permutations
import runpy
if not __debug__:raise SystemExit('Assertions required')
A=runpy.run_path(str(Path(__file__).with_name('separation.py')))['data']()
I=frozenset(range(1,5))
Y=range(12)
X=range(25)
B=set(product(Y,X))
support={(i,j) for i,j in B if A[i][j]}
def a(c,j):return 5*c+j
def b(i):return 5*i
def rect(L,R):
    y={9,10,11}|(set() if R else {0})|set(I-L)|{4+i for i in I-L-R}
    x={a(c,j) for j in L for c in range(5) if c!=j}|{b(i) for i in R}
    cells=set(product(y,x))
    assert cells<=support
    return cells
def strict(u,v):
    i,j=u
    k,l=v
    return A[i][j]*A[k][l]>A[i][l]*A[k][j]
def run():
    assert len(support)==200
    small=[(I,set()),(set(),I)]+[(I-{i},I-{i}) for i in I]
    full=[({1,2},set()),({3,4},set()),(set(),I)]+[
        ({i,j},{i,j}) for i in (1,2) for j in (3,4)]
    pairs=[(u,v) for u,v in combinations(sorted(support),2) if strict(u,v)]
    assert len(pairs)==10204
    for desc in small,full:
        blocks=[rect(*r) for r in desc]
        assert set.union(*blocks)==support
        scores=[sum(u in z or v in z for z in blocks) for u,v in pairs]
        assert min(scores)==(1 if desc is small else 2)
        print('PASS cover',len(blocks),'cells',len(support),'strict determinant pairs',len(scores),
              'smallest number meeting a pair',min(scores))
    # Cross-intersection, diagonal exclusion and an extra class at E_i,b_i.
    for i in I:
        assert (0,a(0,i)) in support and (0,b(i)) not in support
        assert (i,b(i)) in support and (i,a(0,i)) not in support
        assert (4+i,b(i)) not in support
        for j in I:assert ((4+i,b(j)) in support)==(i!=j)
        for j in I:assert ((4+i,a(0,j)) in support)==(i!=j)
    # If two or more of five rectangles contain H, use D_i versus b_i
    # on the remaining <=3 places. Otherwise the unique H-rectangle
    # contains every a-group and excludes all E_i,D_i. Then D_i
    # versus a_i gives disjoint pairs, with a place reserved for E_i,b_i.
    # In either case pair sizes sum to <=3 in a universe of size <=4.
    U=frozenset(range(4))
    sets=[{j for j in U if mask>>j&1} for mask in range(16)]
    compatible=[(s,t) for s,t in product(sets,repeat=2) if s and t and not s&t and len(s|t)<=3]
    orders=list(permutations(U))
    def event(s,t):
        return {p for p in orders if max(p.index(i) for i in s)<min(p.index(j) for j in t)}
    hits=[event(s,t) for s,t in compatible]
    assert all(3*len(h)>=len(orders) for h in hits)
    for k,(s,t) in enumerate(compatible):
        for l,(v,w) in enumerate(compatible):
            if s&w and t&v:assert not hits[k]&hits[l]
    print('PASS four set pairs, permutation test on',len(compatible),'possible pairs')
    weighted=[]
    for i in I:
        weighted.append((5,{(i,b(i))}))
        for j in I-{i}:
            t=min(I-{i,j})
            weighted.extend([(6,{(i,a(i,j)),(4+i,a(t,j))}),
                             (1,{(4+i,b(j))}),
                             (2,{(0,a(i,j)),(4+i,a(0,j))})])
    assert len(weighted)==40 and sum(w*len(c) for w,c in weighted)==224
    for w,c in weighted:
        assert c<=support
        if len(c)==2:assert strict(*c)
    # Check all column-type supersets and the exact capacity formula.
    P=[{j for j in I if k>>(j-1)&1} for k in range(16)]
    cap=[]
    for L,R in product(P,repeat=2):
        u,v,t=len(L),len(R),len(L|R)
        fullblock=rect(L,R)
        actual=sum(w for w,c in weighted if c&fullblock)
        assert actual==6*u*(4-u)+5*(t-u)+(4-t)*v+2*u*((4-t) if v else 3)
        cap.append(actual)
    assert max(cap)==36
    # Every rectangle extends to one of these. Check support by type.
    for j in I:
        for c in range(5):
            if c==j:continue
            assert {i for i in Y if (i,a(c,j)) in support}==set(Y)-{j,4+j}
        assert {i for i in Y if (i,b(j)) in support}==set(Y)-{0,4+j}
    print('PASS 40 weighted constraints, 256 type pairs, capacity 36, demand 224')
    print('PASS rectangle number 6 and refined rectangle number 7')
if __name__=='__main__':run()
