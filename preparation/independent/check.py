"""Finite exact checks for the preparation construction. No external dependencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def scale(row, multiplier):
    return Counter({k:v*multiplier for k,v in row.items() if v})

def mass(row):
    return sum(row.values())

def select(row, target):
    assert 0 <= target <= mass(row)
    return scale(row,Q(target,mass(row))) if target else Counter()

def add(h, *letters):
    z=list(h)
    for v in letters:
        z[v]+=1
    return tuple(z)

def drop(h,*letters):
    z=list(h)
    for v in letters:
        z[v]-=1
    assert min(z)>=0
    return tuple(z)

def ordinary(z, v=None):
    """Enumerate actual position subsets. Optionally require one specified extra position."""
    xs=[g for g in A for _ in range(z[g])]
    out=Counter()
    for mode,n in [('s',K),('r',K-1)]:
        for ps in combinations(xs,n-int(v is not None)):
            y=tuple(ps.count(g)+int(v==g) for g in A)
            out[mode,y]+=1
    return out

def remove_U(row):
    return Counter({key:n for key,n in row.items() if key not in P})

def forced(z):
    row=ordinary(z)
    f=min(row[key] for key in P)
    row['s',u]+=f
    rows=[]
    for c in A:
        copy=row.copy()
        copy[P[c]]-=f
        rows.append(copy)
    return rows

def opt(rows):
    return sum(min(r[k] for r in rows) for k in rows[0] if k[0]=='r')

def reservoir(h, a, b):
    """Check all stop laws, prepared mass and masks on the first two updates."""
    states={('',h):Q(1)}
    z=h
    for t,letter in enumerate((a,b),1):
        den=comb(K+t,K)
        req=forced(z)
        nxt=Counter()
        for c in A:
            actual=Counter()
            prep=0
            for (m,q),p in states.items():
                unit=p/(K+t)
                skip=unit*(t+(q==u))
                actual['s',q]+=skip
                if c==letter:
                    nxt[m+'*',q]+=skip
                for d in A:
                    if not q[d] or (q==u and d==c):
                        continue
                    w=drop(q,d)
                    actual['r',w]+=unit*q[d]
                    if q!=u:
                        prep+=unit*q[d]
                    if c==letter:
                        nxt[m+'r',add(w,c)]+=unit*q[d]
            assert scale(actual,den)==req[c]
            assert prep*den==opt(req)
        assert mass(nxt)==1
        states=nxt
        z=add(z,letter)
    masks=Counter()
    for (m,q),p in states.items():
        masks[m]+=p*D
    return masks

def uniform_flex(c, amount=1, excluded=None):
    allowed=[g for g in A if g not in (c,excluded)]
    return Counter({P[g]:Q(amount,len(allowed)) for g in allowed}) if amount else Counter()

def partial(h, mask, v, policy):
    """Return one fixed row (skips + prepared) and c-dependent flexible rows."""
    zero=[Counter() for c in A]
    B=[uniform_flex(c,K-1) for c in A]
    if h==u:
        if mask=='**':
            return Counter({('s',u):4}),B
        listed=Counter({('s',drop(add(u,v),r)):1 for r in A if r!=v})
        for r,s in combinations([g for g in A if g!=v],2):
            listed['r',drop(add(u,v),r,s)]+=1
        M=Q((K-1)*(K+3),3)
        flex=[uniform_flex(c,d,v) for c in A]
        if policy is not None:
            g=policy[mask,v]
            flex[v]=Counter({P[g]:1})
        return select(listed,M-d),flex
    p=Q(K+3,3)
    X=Q(K*(K+3),6)
    G0=remove_U(ordinary(h))
    if mask=='**':
        return select(G0,p),zero
    Gv=ordinary(h,v)
    if mask=='*r':
        return select(remove_U(Gv),X),zero
    if h.count(0)>=2:
        pool=remove_U(Gv)+(G0-select(G0,p))
        assert sum(bool(Gv[k]) for k in P)<=1
        for key in P:
            if Gv[key]:
                pool[key]+=min(2,Gv[key])
        return select(pool,2*X),zero
    if v!=i:
        return select(Gv,2*X),zero
    W=Q((K+1)*(K+3),3)
    fixed=remove_U(Gv)+(G0-select(G0,p))+Counter({('s',u):2})
    ratio=Q(W-d,mass(fixed)+K-1)
    assert 0<=ratio<=1
    return scale(fixed,ratio),[scale(B[c],ratio)+uniform_flex(c,d,j) for c in A]

def check(h, policy=None):
    losses={}
    for a,b in product(A,repeat=2):
        masks=reservoir(h,a,b)
        req=forced(add(h,a,b))
        fixed=Counter()
        flex=[Counter() for c in A]
        for m,v in [('**',None),('r*',a),('*r',b)]:
            s,f=partial(h,m,v,policy)
            fixed+=s
            for c in A:
                assert mass(s)+mass(f[c])==masks[m]
                flex[c]+=f[c]
        rest=[]
        for c in A:
            used=fixed+flex[c]
            assert used<=req[c],(K,h,a,b,c,used-req[c])
            rest.append(req[c]-used)
            assert mass(rest[-1])==masks['rr']
            assert all(rest[-1][k]==rest[0][k] for k in rest[-1] if k[0]=='s')
        loss=opt(req)-opt(rest)-sum(n for (mode,w),n in fixed.items() if mode=='r')
        expected=0
        if h==u and a==b:
            expected=2*L
        elif h==u and K==3:
            g=3-a-b
            expected=Q(1,2) if policy is None else int(policy['r*',a]==g or policy['*r',b]==g)
        elif h.count(0)==1 and (a,b)==(i,j):
            expected=L
        assert loss==expected,(K,h,a,b,loss,expected)
        losses[a,b]=loss
    return losses

def partitions(n, top):
    if n==0:
        yield ()
    for part in range(min(n,top),0,-1):
        for rest in partitions(n-part,part):
            yield (part,)+rest

for K in range(3,8):
    A=range(K)
    D=comb(K+3,K)
    u=(1,)*K
    P=[('r',drop(u,g)) for g in A]
    d=Q((K-1)*max(6-K,0),6)
    L=(K-1)*d/(K-2)
    i,j=0,1
    full=check(u)
    missing=check(add(drop(u,i),j))
    print(f'K={K} D3={D} units: u,aa={full[0,0]} u,ab={full[0,1]} hij,ij={missing[i,j]} other hij all zero')
    other=[h+(0,)*(K-len(h)) for h in partitions(K,K) if len(h)<=K-2]
    for h in other:
        assert all(loss==0 for loss in check(h).values())
    print(f'K={K} additional multiple-missing histogram shapes: {len(other)} all zero')
    if K==3:
        keys=list(product(('r*','*r'),A))
        stats=Counter()
        mins=full.copy()
        for gs in product(*[[g for g in A if g!=v] for m,v in keys]):
            losses=check(u,dict(zip(keys,gs)))
            stats[sum(f for (a,b),f in losses.items() if a!=b)]+=1
            for a,b in losses:
                mins[a,b]=min(mins[a,b],losses[a,b])
        assert all(mins[a,b]==(4 if a==b else 0) for a,b in mins)
        print(f'K=3 checked {sum(stats.values())} extreme single-history policies; six-pair loss counts {dict(sorted((int(k),v) for k,v in stats.items()))}')
print('PASS')
