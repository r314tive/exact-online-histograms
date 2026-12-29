"""Exhaustive short deterministic strategies for the signed change of measure.

All expectations in a three-position experiment are scaled by eight.
Each read node specifies BOTH immediate mixed-answer indicators and two
continuation trees. Skipping has only one possible continuation.
"""
import sys
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Assertions required")

def small_counts():
    cases = 0
    for n in range(2,81):
        den = comb(n+1,2)
        for a in range(n+1):
            b = n-a
            rowA = [comb(a+1,2),(a+1)*b,comb(b,2)]
            rowB = [comb(a,2),a*(b+1),comb(b+1,2)]
            L = [min(x,y) for x,y in zip(rowA,rowB)]
            assert den-sum(L) == max(a,b)
            for mask in product((0,1),repeat=3):
                mu = [cap*bit for cap,bit in zip(L,mask)]
                A,B = rowA[1]-mu[1],rowB[1]-mu[1]
                debit = den-sum(mu)-max(a,b)
                assert B-A == a-b
                assert A+B <= abs(a-b)+2*debit
                cases += 1
    print("scaled skip-box vertices checked",cases)

def trees(depth):
    if not depth:
        yield None
        return
    sub = list(trees(depth-1))
    for child in sub:
        yield (None,child,child)
    for X in product((0,1), repeat=2):
        for A,B in product(sub, repeat=2):
            yield (X,A,B)

def read_path(tree, word):
    path=[]
    for i,letter in enumerate(word):
        X = tree[0]
        if X is not None:
            path.append((i,X,letter))
        tree = tree[1+letter]
    return path

words = list(product((0,1), repeat=3))

def check(cells,r):
    last = cells[-1]
    gamma = {(j,t):2+j for j in range(last+1) for t in range(j,last+1)}
    C = {(j,p,t): (sum(1+j+u+v for u in range(p+1,t+1)
                        for v in range(t,last+1)) - (8-t))
          for j in range(last+1) for p in range(j-1,last+1)
          for t in range(max(j,p),last+1)}
    theta = {}
    for j in range(last+1):
        for p in range(last,j-1,-1):
            assert C[j,p,p]+gamma[j,p] <= 0
            theta[j,p] = max([0]+[C[j,p,t]+gamma[j,t]+theta[j,t] for t in range(p+1,last+1)])
    size = 0
    strict = 0
    bad_unsigned = bad_no_ratio = 0
    for tree in trees(3):
        size += 1
        paths = [read_path(tree,w) for w in words]
        for j in range(last+1):
            # Direct H_j: average over all fair pre-switch letters and both U.
            h_partial = h_full = h_unsigned = 0
            f_exact = f_upper = f_unweighted = 0
            start = cells.index(j)
            for w,path in zip(words,paths):
                mult = (1 << (2-start)) if len(set(w[start:])) == 1 else 0
                U = w[-1]
                prev = j-1
                seen = []
                for i,X,current in path:
                    if i < start:
                        continue
                    t = cells[i]
                    k = len(seen)
                    c,g = C[j,prev,t],gamma[j,t]
                    direct = mult*(c+g*(X[1-U]-X[U]))
                    h_full += direct
                    if k < r:
                        h_partial += direct
                        h_unsigned += mult*(c+g*X[1-U])
                        if k == 0:
                            f_exact += c
                            f_unweighted += c
                            f_upper += c
                        elif min(seen) == max(seen):
                            R = seen[-1]
                            e = X[1-R]
                            signed = c+g*(e-X[R])
                            f_exact += (1 << (k-1))*signed
                            f_unweighted += signed
                            f_upper += (1 << (k-1))*(c+g*e+(theta[j,t] if k+1==r else 0))
                    prev = t
                    seen.append(current)
            assert h_partial == f_exact
            assert h_full <= f_upper
            strict += h_full < f_upper
            bad_unsigned += h_unsigned != f_exact
            bad_no_ratio += h_partial != f_unweighted
    assert size == 44205 and strict > 0 and bad_unsigned > 0
    if r==3:
        assert bad_no_ratio > 0
    print("cells",cells,"cutoff",r,"trees",size,"tree-switch pairs",size*(last+1),
          "strict",strict,"errors of unsigned and no-ratio controls",bad_unsigned,bad_no_ratio)

print(sys.version)
small_counts()
for cells in ((0,1,2),(0,0,1),(0,1,1)):
    for r in (2,3):
        check(cells,r)
print("PASS")
