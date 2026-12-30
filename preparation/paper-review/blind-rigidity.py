"""Independent finite sanity checks. No machine files, nonlocal calls or floats.
Run using nice -n 15 /usr/bin/python3 -IB blind-rigidity.py
"""
from itertools import product, combinations_with_replacement
from math import comb, factorial, prod
from fractions import Fraction as Q


def ternary():
    # Array in clockwise then counterclockwise order. Units are half-twentieths.
    I = range(3)
    pairs = [((i+d)%3, (i-d)%3) for d in (1, -1) for i in I]
    profiles = set()
    for r0 in product(range(3), repeat=3):
        for s0 in product(range(3), repeat=3):
            r = {(a,b):r0[a] if b==(a+1)%3 else 2-r0[a] for a,b in pairs}
            s = {(a,b):s0[b] if b==(a+1)%3 else 2-s0[b] for a,b in pairs}
            costs = {}
            for a,b in product(I,repeat=2):
                counts = [1+(a==i)+(b==i) for i in I]
                mult = [counts[(g+1)%3]*counts[(g-1)%3] for g in I]
                F = min(mult)
                cost = 0
                for g in I:
                    deductions = []
                    for c in I:
                        v = 2*int(c!=g) # double skip
                        if g not in (a,c):
                            v += r[a,3-a-g] if a==c else 2
                        if g not in (b,c):
                            v += s[3-b-g,b] if b==c else 2
                        deductions.append(v+2*F*(g==c))
                    assert max(deductions)<=2*mult[g]
                    cost += max(deductions)-2*F
                assert cost==(8 if a==b else max(r[a,b],s[a,b]))
                costs[a,b]=cost
            profiles.add(tuple(costs[e] for e in pairs))
    feasible = {w for w in product(range(3),repeat=6)
                if all(w[i]+w[3+j]>=2 for i in I for j in I if i!=j)}
    def below(a,b):
        return all(x<=y for x,y in zip(a,b))
    assert profiles <= feasible and (2,)*6 in profiles
    assert all(any(below(q,t) for q in profiles) for t in feasible)
    minimal = {t for t in feasible if not any(t!=q and below(q,t) for q in feasible)}
    triangles = {tuple([a if j==i else 2-b for j in I]+[b if j==i else 2-a for j in I])
                 for i in I for a in range(3) for b in range(3-a)}
    assert minimal == triangles and minimal<=profiles and (2,)*6 not in minimal
    for weight in product(range(3),repeat=6):
        actual = min(sum(x*y for x,y in zip(t,weight)) for t in profiles)
        predicted = 2*min(sum(weight[:3]),sum(weight[3:]),
                          sum(weight)-max(weight[i]+weight[i+3] for i in I))
        assert actual==predicted
    print('K3 half-grid:',len(profiles),'attained,',len(feasible),'budgets,',
          len(minimal),'minimal. Equal-to-one counterexample confirmed.')


def earlier():
    # K=3 at (2,1,0) on the first extra letter. Rows are in quarters.
    # Columns are skip, read old (1,1,0), read old (2,0,0).
    original=(1,2,1)
    first=[(0,1,0) if a==0 else (0,0,1) for a in range(3)]
    second=[(skip,y,x) for skip,x,y in first]
    retained=[(1,1,0)]*3
    branches=[first,second,retained]
    for a in range(3):
        assert tuple(sum(row[a][i] for row in branches) for i in range(3))==original
    after=sum(sum(min(x[i] for x in branch) for i in (1,2)) for branch in branches)
    extra=Q(sum(original[1:])-after,4)
    assert extra==Q(1,2) and Q(3,27)*extra==Q(1,18)
    print('K3 earlier increase',extra,'uniform increment',Q(3,27)*extra)


def arrangements(letters):
    if not letters:
        yield ()
        return
    i,*tail = letters
    for rest in arrangements(tail):
        yield rest
        yield ((i,),)+rest
    for j in tail:
        for rest in arrangements([k for k in tail if k!=j]):
            yield ((i,j),)+rest


def rank(rows):
    basis = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in basis:
                basis[i]=row
                break
            b = basis[i]
            row=[u*b[i]-v*row[i] for u,v in zip(row,b)]
    return len(basis)


def larger(K):
    labels=range(K)
    blocks=list(arrangements(labels))
    for plan in blocks:
        M=[[int(i==j) for j in labels] for i in labels]
        for part in plan:
            if len(part)==1:
                M[part[0]][part[0]]=0
            else:
                i,j=part
                M[i][j]=M[j][i]=1
        assert rank(M)==K-len(plan)
    # Twice the excess after division by H q. Integer probabilities before normalization.
    def cost(plan,p,b):
        return sum((K-1)*p[t[0]]*b[t[0]] if len(t)==1
                   else 2*(p[t[0]]*b[t[1]]+p[t[1]]*b[t[0]]) for t in plan)
    uniform=set()
    for p in combinations_with_replacement(range(1,4),K):
        for b in (p,p[::-1]):
            costs={t:cost(t,p,b) for t in blocks}
            for s in range(K+1):
                best=min(costs[t] for t in blocks if len(t)>=s)
                assert best==(K-1)*sum(sorted(i*j for i,j in zip(p,b))[:s])
                if p!=b:
                    continue
                actual={t for t in blocks if len(t)>=s and costs[t]==best}
                tau=p[s-1] if s else 0
                predicted={t for t in blocks if len(t)==s
                           and all((i,) in t for i in labels if p[i]<tau)
                           and all(p[i]<=tau for a in t for i in a)
                           and all(K==5 and p[i]==p[j]==tau for a in t
                                   if len(a)==2 for i,j in [a])}
                assert actual==predicted
                if p==(1,)*K:
                    uniform |= actual
    assert len(uniform)==(16 if K==4 else 142)
    for s in range(K//2+1):
        extra=min(sum((K-1)*(K+8) if len(a)==1 else 4*(K+4) for a in t)
                  for t in blocks if len(t)>=s)
        assert extra==4*s*(K+4)
    d=Q((K-1)*(6-K),6)
    Dq=d*(K-1)/(K-2)
    assert 2-d/(K-2)>=Dq/2 and 1+2*d/(K-2)<=2
    n=0
    for j in labels:
        z=[1+2*(i==j) for i in labels]
        for b in labels:
            if b==j:
                continue
            w=[z[i]-(i==b) for i in labels]
            assert w[b]==0
            for a in labels:
                h=[w[i]-(i==a) for i in labels]
                if min(h)<0:
                    continue
                n+=1
                gset=[g for g in labels if g not in (j,b)]
                assert len(gset)>=2 and Dq<=2
                for g in gset:
                    old=lambda v,k:prod(comb(x,int(i!=k)) for i,x in enumerate(v))
                    assert old(w,g)==0
                    F=min(old(z,i) for i in labels)
                    assert min(old(z,g)-F*(g==c) for c in labels)==2
        words=factorial(sum(z))//factorial(3)
        assert 6*words==factorial(K)*(K+1)*(K+2)
    print('K',K,'block tables',len(blocks),'uniform optimizers',len(uniform),
          'full invariance cases',n,'Dq',Dq)


if __name__=='__main__':
    ternary()
    earlier()
    larger(4)
    larger(5)
