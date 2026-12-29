"""Finite exact checks for the quantitative width bound. Run python3 -IB quantitative.py."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from collections import Counter


def shift(x, d, n=1):
    y=list(x)
    y[d]+=n
    return tuple(y)


def answer(x,b):
    # A direct count of omitted position subsets, independent of the formula.
    k=len(x)
    labels=[i for i,n in enumerate(x) for _ in range(n)]+[b]
    counts=Counter()
    for omitted in combinations(range(len(labels)),len(labels)-k):
        y=list(shift(x,b))
        for t in omitted:
            y[labels[t]]-=1
        counts[tuple(y)]+=1
    assert counts.total()==comb(len(labels),k)
    return counts


def optimal(x,b):
    k=len(x)
    rows=[answer(x,t) for t in range(k)]
    common=rows[0].copy()
    for P in rows[1:]:
        common &= P
    return common,rows[b]-common,rows[b]


def check_deficits(C,R,P,subset,den,eps,ideal_total):
    assert sum(R[y] for y in subset)==ideal_total
    assert all(C[y]>0 for y in subset)
    # Test every extreme point on the requested coordinates, and their average.
    for block in ((),tuple(subset),*((y,) for y in subset)):
        deficit={y:eps/len(block) for y in block}
        actual_skip={y:Q(C[y],den)-deficit.get(y,0) for y in P}
        actual_read={y:Q(P[y],den)-actual_skip[y] for y in P}
        assert all(w>=0 for w in actual_skip.values())
        assert all(w>=0 for w in actual_read.values())
        assert all(actual_skip[y]>0 for y in C)
        assert sum(actual_skip.values())+sum(actual_read.values())==1
        spent=sum(actual_read[y] for y in subset)
        assert spent==Q(ideal_total,den)+sum(deficit.values())
        assert spent<=Q(ideal_total,den)+eps


def support_checks(k):
    A=(1,)*k
    d2,d3=comb(k+2,k),comb(k+3,k)
    eps=Q(1,4*(k+3)*d3)
    pairs={(i,j):shift(shift(A,i,-1),j) for i,j in permutations(range(k),2)}
    for (i,j),h in pairs.items():
        others=[g for g in range(k) if g not in (i,j)]
        ys={g:shift(shift(h,g,-1),i) for g in others}
        for s in (1,2):
            # With arbitrary positive excess the read support is bounded by
            # the full answer support, including h itself.
            common=None
            for suffix in product(range(k),repeat=s):
                z=h
                for a in suffix: z=shift(z,a)
                row=set(answer(z,i))
                common=row if common is None else common & row
            assert common=={h,A,*ys.values()}
        for g,y in ys.items():
            covered={p for p,v in pairs.items() if all(a<=b for a,b in zip(y,shift(v,i)))}
            assert covered=={(i,j),(g,j)}
            other=pairs[g,j]
            joint=tuple(min(a,b) for a,b in zip(shift(h,i),shift(other,i)))
            assert joint==y and sum(joint)==k
        C1,R1,P1=optimal(shift(h,i),i)
        assert (P1[A],C1[A],R1[A])==(4,3,1)
        assert R1[h]==0
        C2,R2,P2=optimal(shift(h,i,2),i)
        assert R2[h]==R2[A]==0
        check_deficits(C2,R2,P2,(A,h),d3,eps,0)
        assert optimal(shift(h,j),i)[0][h]==3
        assert optimal(shift(shift(h,j),i),i)[0][h]==3
        for g,y in ys.items():
            assert (P1[y],C1[y],R1[y])==(2,1,1)
            check_deficits(C1,R1,P1,(A,h,y),d2,eps,2)
            assert optimal(shift(h,g),g)[0][h]==2
            C,R,_=optimal(shift(h,g,2),i)
            assert C[h]==3 and R[y]==1
    print("PASS support and deficit K",k,"pairs",len(pairs),"triples",len(pairs)*(k-2),flush=True)


def arithmetic(k):
    d2,d3=comb(k+2,k),comb(k+3,k)
    beta=Q(d2,d3)
    assert beta==Q(3,k+3)<=Q(1,2)
    assert 10*(k-2)*(k+3)-3*(k+1)*(k+2)==(k-3)*(7*k+22)
    assert 2*beta*d2<=10*(k-2)
    for fraction in (Q(0),Q(1,24),Q(1,2),Q(3,4),Q(1)):
        eps=fraction/(4*(k+3)*d3)
        u,t=eps*d3,eps*d2
        assert 0<=u<=Q(1,24) and t==beta*u<=u/2
        L=Q(1,k+1)-Q(2,d2)-2*eps
        s=Q(3,d2)-eps
        assert L==(k-2-4*t)/(2*d2)>0 and s==(3-t)/d2>0
        assert eps<Q(1,d3)
        assert k-2-4*t>=Q(11,12)*(k-2)
        assert 3-t>=Q(11,4)
        assert (k-2-4*t)*(3-t)>=Q(121,48)*(k-2)>Q(5,2)*(k-2)
        leakage=eps/(L*s)
        assert leakage==2*u*beta*d2/((k-2-4*t)*(3-t))<=4*u
        r=Q(3,d3)/s
        normal=r*(Q(1,d3)+eps)/(Q(3,d3)-eps)
        unusual=(Q(1,d3)+eps)/(Q(2,d2)-eps)
        assert r/beta==1/(1-t/3)
        assert normal/(beta/3)==(1+u)/((1-t/3)*(1-u/3))
        assert unusual/(beta/2)==(1+u)/(1-t/2)
        multiplier=(1+u)/(1-u/2)
        assert max(r/beta,3*normal/beta,2*unusual/beta)<=multiplier<=1+2*u
        assert normal<=unusual
        base=beta+(k-3)*beta/3+beta/2
        assert base==1-Q(3,2*(k+3))
        total=r+(k-3)*normal+unusual+leakage
        assert total<=(1+2*u)*base+4*u<1
        if fraction==1 and k in (3,4,5,6,7):
            print("PASS endpoint K",k,"epsilon",eps,"exact upper",total,"relaxed upper",(1+2*u)*base+4*u,flush=True)


if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions required")
    for k in range(3,8): support_checks(k)
    for k in range(3,513): arithmetic(k)
    print("PASS arithmetic K 3..512 at five rational excess values each")
