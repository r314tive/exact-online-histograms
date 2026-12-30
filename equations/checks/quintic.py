"""Small exact checks for the two-axis triangular quintic."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as F
from math import prod
from itertools import product

def vals(a,b):
    def diffs(X,j):
        t=X[j]
        C=[prod(1-t/F(s) for s in X[1:i+1]) for i in range(5)]
        return [1]+[y-x for x,y in zip(C,C[1:])]
    x=[diffs(a,j) for j in range(5)]
    y=[diffs(b,j) for j in range(5)]
    for i,j in product(range(5),repeat=2):
        v=sum(x[i][k]*y[j][l] for k in range(5) for l in range(6-k) if l<5)
        assert bool(v) == (i+j==0 or i+j>5)
        if v: print((i,j), v)

def check(A,B):
    print("X",A,"Y",B)
    vals(A,B)
    for X in A,B:
        E=sorted(X[2:4])
        M=max(E)*(E[1]-E[0])**2*(X[4]-X[1])**2/16
        req=sorted(X)
        gaps=[(p,q) for p,q in zip(req,req[1:]) if (p in (0,X[4]) or q in (0,X[4]))]
        print("upper",M,"fixed",sorted([0,X[4]]),"gaps",gaps)
        for u,v in gaps:
            pts=[F(u+v,2)]+ [F(i) for i in range(int(u),int(v+1)) if u<i<v]
            m=max((abs(prod(x-s for s in X)),x) for x in pts)
            print("  lower",m[0],"at",m[1],">",M)
            assert m[0]>M

if __name__=="__main__":
    for p in (None,2503):
        e=F(1,p) if p else F(0)
        A=[F(t)-i*e for i,t in enumerate((0,13,14,20,25))]
        B=[F(t)-i*e for i,t in enumerate((0,27,26,20,15))]
        check(A,B)
