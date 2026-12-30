"""Finite tests for the separate, fixed-branch statement at affine194.
Run verify194.py as well. Assertions and exact rational arithmetic required."""
from pathlib import Path
from fractions import Fraction as Q
import runpy
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
v=runpy.run_path(str(here/'verify194.py'))
read,split,parse,prepare=[v[k] for k in ('read','split','parse','prepare')]
A,I,Y,X,extend=[v[k] for k in ('A','I','Y','X','extend')]
from collections import Counter
from itertools import product
def echelon(rows,basis=None):
    basis={} if basis is None else basis.copy()
    for row in rows:
        rem={k:Q(x) for k,x in row.items() if x}
        while rem:
            j=min(rem)
            d=rem[j]
            if j not in basis:
                basis[j]={k:x/d for k,x in rem.items()}
                break
            for k,x in basis[j].items():
                rem[k]=rem.get(k,0)-d*x
                if not rem[k]:del rem[k]
    return basis
def rank(rows):return len(echelon(rows))
U=[tuple(c for c in A if c!=i) for i in A]
def augmented(m):
    r=Counter()
    for (c,t),x in m.items():
        w=list(Y[t])
        if c>=0:w.remove(c)
        r[c,tuple(w)]+=x
    for w,x in prepare(m).items():
        r[-2,w]=x
        for c in A:r[c,w]-=x
    assert min(r.values())>=0
    return +r
def mix(r,tab):
    m=Counter()
    for i,x in r.items():
        for k,y in tab[i].items():m[k]+=x*y
    return m
def eq(x,*terms):
    z=Counter()
    for f,r in terms:
        for j,y in r.items():z[j]+=Q(f)*y
    assert dict(x)=={j:w for j,w in z.items() if w}
def special(branch):
    for i,k in zip(I,(45,34,27,21),strict=True):
        M,N,P,Qb,R=[branch[ab] for ab in [(k-1,-1),(k-1,0),(k,0),(k,i),(k,1+i%4)]]
        for m in M,N,P,Qb,R:
            assert (0,U[0]) not in m
        assert M[0,U[i]] and P[0,U[i]] and R[0,U[i]] and Qb[i,U[i]]
        assert any(c==0 and w[:3]==(0,0,0) for c,w in N)
        for m in M,P,R:
            assert all((0,U[j]) not in m for j in A if i!=j)
        assert not Qb[0,U[i]]
        for m in Qb,R:assert all(w[:3]!=(0,0,0) for c,w in m if c==0)
        assert all(w[:2]==(0,0) and len(set(w))==3 for c,w in M if c==i)
        assert all(w[:3]==(0,0,0) for c,w in P if c==i)
        for m in M,P,N,Qb,R:
            assert all((j,U[j]) not in m for j in A if j!=i)
        for m in N,R:assert all(w==U[i] for c,w in m if c==i)

def gap(branch):
    def G(ab):
        m=branch[ab]
        assert (-1,A) not in m
        assert all(c<0 or (w in U and U[c]!=w) for c,w in m)
        return {(c,U.index(w)):56*x for (c,w),x in m.items() if c>=0}
    H=G((75,0))
    Eb={i:G((75,i)) for i in I}
    D={i:G((132+2*i,-1)) for i in I}
    J={i:G((s,1+i%4)) for i,s in zip(I,(119,129,132,141),strict=True)}
    Yb={i:{(c,j):x for c in A for j in A if c!=j and
           (x:=(int(j==i) if c==0 else int(j==0) if c==i else
                Q(1,4)*int(j==0)+Q(3,4)*int(j==i)))} for i in I}
    Z={i:{(c,j):Q(1,3 if c in (0,i) else 2) for c in A for j in I if j!=i and j!=c} for i in I}
    O={(c,j):Q(1,4) if not c else 1 for c in A for j in A if (not c and j) or (c and not j)}
    assert rank([*Yb.values(),*Z.values()])==8
    assert rank([*Eb.values(),*D.values()])==8
    assert rank([H,*Eb.values(),*D.values(),*J.values()])==8
    eq(H,*[(Q(1,2),z) for z in Z.values()])
    for i in I:
        eq(Eb[i],*[(Q(2,3),Yb[j]) for j in I if j!=i])
        eq(D[i],(Q(2,9),Eb[i]),(Q(8,9),Z[i]))
        eq(J[i],(Q(8,27),Yb[i]),(Q(4,27),O),*[(Q(1,3),Z[j]) for j in I if j!=i])
        eq(J[i],*[(Q(8,21) if j==i else Q(16,189),Yb[j]) for j in I],
                *[(Q(-1,21) if j==i else Q(2,7),Z[j]) for j in I])
        # Projection onto column i kills exactly Y_j for j!=i and Z_i.
        col=lambda z:{c:x for (c,j),x in z.items() if j==i}
        assert all(not col(Yb[j]) for j in I if j!=i) and not col(Z[i])
        assert rank([col(Yb[i]),*[col(Z[j]) for j in I if j!=i]])==4
    assert rank([{c:x for (c,j),x in y.items() if j==0} for y in Yb.values()])==4
    assert 2*Q(8,21)>3*Q(16,189)
    print('PASS 13 by 20 matrix, rank 8, signed coordinates and restricted spans for gap to 9')
def main():
    _,mid,last=read(here/'affine194.json')['layers']
    tx=split(mid,194)[1]
    routes={ab:m for ab,m in tx.items() if m}
    raw=[parse(m) for m in last]
    labels=[augmented(m) for m in raw]
    orig=read(here.parents[1]/'constrained'/'affine197.json')
    old=split(orig['layers'][1],197)[1]
    original=[parse(m) for m in orig['layers'][2]]
    branch={ab:mix(m,labels) for ab,m in routes.items()}
    for ab,m in routes.items():assert augmented(mix(m,raw))==branch[ab]
    changed={ab for ab,m in routes.items() if mix(m,raw)!=mix(old[ab],original)}
    assert len(changed)==80
    K=(45,34,27,21)
    exception={(k-1,b) for k in K for b in (-1,0)}|{(k,b) for k in K for b in A}
    moving={(k,-1) for k in K}
    pure={ab for ab,m in branch.items() if (-1,A) not in m and all(c<0 for c,w in m)}
    assert len(pure)==926 and changed.isdisjoint(pure|exception)
    ordinary=set(routes)-exception-pure
    assert len(ordinary)==95
    for ab in ordinary:
        m=branch[ab]
        assert all(c<0 or w in U for c,w in m)
        if any((j,U[j]) in m for j in A):
            assert all(w==U[0] for c,w in m if c==0)
    assert rank([{j:branch[s,i][j,U[j]] for j in A} for i,s in zip(I,(119,129,132,141),strict=True)])==4
    assert branch[22,4][-1,A]>0 and all((-1,A) not in branch[s,i] for i,s in zip(I,(119,129,132,141),strict=True))
    assert rank([branch[ab] for ab in pure-moving])==160
    assert rank(list(branch.values()))==188 and rank(list(routes.values()))==194
    print('PASS 80 changed branch laws, all 926 pure and 28 exceptional untouched at center, 160/188/194 ranks')
    gap(branch)
    axes=read(here/'affine194-axes.json')
    assert all((tag==1 and i>=174) or (tag==0 and (i,c) in moving) for tag,i,c,t,*q in axes)
    # Only exceptional branch responses and the four pure skip rows can vary.
    assert not any(t>=174 for ab,m in routes.items() if ab not in exception for t in m)
    constant=echelon(m for ab,m in branch.items() if ab not in exception|moving)
    common={(ab,w):set(A) for ab in exception|moving for w in X}
    for a,d in product(I,repeat=2):
        paths={ab:m.copy() for ab,m in routes.items()}
        final=[m.copy() for m in raw]
        for tag,i,c,t,*q in axes:
            row,k=(final[i],(c,t)) if tag else (paths[i,c],t)
            row[k]+=Q(q[a-1])+Q(q[d+3])
            if not row[k]:del row[k]
        lastaug=[augmented(m) for m in final]
        varied={}
        for ab in exception|moving:
            response=mix(paths[ab],final)
            varied[ab]=mix(paths[ab],lastaug)
            assert augmented(response)==varied[ab]
            for w in X:
                val=[response.get(k,0) for k in extend[w]]
                common[ab,w].intersection_update(i for i in A if val[i]==min(val))
                assert common[ab,w]
        special(varied)
        assert all(all(c<0 and w!=A for c,w in varied[ab]) for ab in moving)
        assert len(echelon(varied.values(),constant))==186
    print('PASS all vertices rank 186, branch common minimizers, 20 distinct exceptional witnesses')
    print('FIXED BRANCH minimum 160 + 20 + 4 + 1 + 9 = 194')
if __name__=='__main__':main()
