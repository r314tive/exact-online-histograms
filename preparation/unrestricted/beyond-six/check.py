"""Finite equalities and supports for the bound 4 D + 5 d <= 108.
This script reads the prescribed machine, exposed face and support definitions.
It does not load any proposed width-188 family, optimizer or LP search model.
"""
from pathlib import Path
import runpy, os, sys
assert __debug__
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
gamma,omega=Q(45,112),Q(15,112)

def seven():
    # Intersection of the possible seventh skip histograms for each state.
    # No condition on the seventh preparation deficit.
    cap=[set(Y)for _ in range(179)]
    histories=0
    for y,c in product(Y,A):
        past=(*y,c)
        # Exact response on reading the seventh input b has denominator 21.
        vals=[Counter(combinations(word(*past,b),5))for b in A]
        common=vals.pop()
        for row0 in vals:common&=row0
        assert sum(common.values())==6+int(len(set(past))==5)
        mu0=mu(past)
        for s,w in mu0.items():
            assert w>0
            cap[s]&=set(common)
        histories+=1
        if past==(0,1,2,3,4,0):key=mu0; target=common
    assert histories==630
    for i in I:
        z=K[i]
        assert cap[z]=={skip(i)}
        assert {k for k in key if skip(i)in cap[k]}=={z}
        assert key[z]==82 and target[skip(i)]==1
        assert Q(56*672,21*82)==Q(896,41)
    print("PASS 630 history representatives, k(K_i)=896/41 using only exact stop seven and minimum reads")

def census():
    # For rank four enumerate all off-axis graphs and the rank charge.
    counts=Counter()
    for mask in range(64):
        pairs=list(combinations(range(4),2))
        off=[e for j,e in enumerate(pairs)if mask>>j&1]
        seq=sorted(sum(i in e for e in off)for i in range(4))
        lower=6-len(off)+sum(i>=2 for i in seq)
        assert lower>=4
        if lower==4:counts[tuple(seq)]+=1
    assert counts=={(3,3,3,3):1,(1,1,1,3):4,(1,1,1,1):3}
    # Once d,m,o are removed and r is unavailable at the root, all
    # non-root blocks are r, with a nonzero centre and three local axes.
    left=[]
    for types in product('erfu',repeat=4):
        if types[0]=='r':continue
        sizes={'e':4,'r':4,'f':6,'u':5}
        lower=4+types.count('e')-types.count('f')+sum(sizes[x]for x in types)
        if lower<=21:
            assert lower==21 and types[1:]==('r',)*3
            left.append(''.join(types))
    assert set(left)=={'errr','frrr','urrr'}
    print('PASS 64 off-axis graphs and residual rank count',left)

def graph_checks():
    for v in I:
        av={a(v,x)for x in notin(v)}
        for w in cand:
            four=set(combinations(w,4))
            loc=four&edges(v)
            if loc&av and len(loc)>1:assert not four&(X30-edges(v))
            if four&shared:assert all(not skipmat[w][sub(v,p)]for p in notin(v))
        assert not foot(B(v))-shared
        for p in notin(v):
            # A lifted row with a different source has no local v contacts.
            assert all(not(foot((K[q],p))&edges(v))for q in I)
            k,c=(K[p],v),(K[p]+2,v)
            sig=sub(v,p)
            for z in (k,c):
                assert z in all854 and not(foot(z)-shared-edges(v))
                assert proj(z,n(v,p))==lin((-1,S(z,sig)))
                assert all(not proj(z,n(v,x))for x in notin(v,p))
            assert not shared0(c)
            assert foot(c)=={n(v,p)}|{a(v,x)for x in notin(v,p)}
            for x in notin(v,p):
                assert proj(c,a(v,x))==lin((3,P(c,a(v,x))),(-1,S(c,sig)))
            for q in notin(v):
                eq((1,C(v,p,n(v,q))),(-int(q==p),unit))
        for y in edges(v):eq(*((1,C(v,p,y))for p in notin(v)),(-1,unit))
    print("PASS 251 graph supports, four blocks, 12 ordered pairs, mixed-sigma and mixed-a functional tests, C sum and n pivots")

def row_checks():
    for r,t,j,k in permutations(I):
        z=B(t); wr=skip(r)
        # The previous identity on the eighth face holds modulo the
        # conditional k law proved in seven().
        eq(*((alpha,P(z,word(0,0,t,h0)))for h0 in notin(t)),
           *((alpha,S(z,skip(h0)))for h0 in notin(t)),(alpha,fixed(t)),(-18,unit))
        assert {V(r,j),V(r,k),V(j,k)}=={word(0,0,t,h0)for h0 in notin(t)}
        assert all((-2,v)in sp[z]for v in [V(r,j),V(r,k)])
        # Transverse comparison at X. Every summand is nonnegative
        # by the no-mark hypothesis and the square, not by LP alone.
        X0=(K[r],t)
        for h0,x in ((j,k),(k,j)):
            v=V(r,h0); y=dbl(t,x); rr=R(r,t)
            assert v==word(0,0,t,x)
            eq((3*alpha,P(X0,v)),(-2*alpha,S(X0,y)),
               (3*beta,P(rr,v)),(-2*beta,S(rr,y)),(-3*beta,P(R(r,h0),v)))
        for i in notin(t):
            eq((beta,S(R(i,t),skip(i))),(-alpha,S(z,skip(i))),(-beta,S(Qb(i),skip(i))))
            common=set.intersection(sp[K[i],0],*(sp[R(i,h0)]for h0 in notin(i)))
            assert {(c,v)for c,v in common if c<0}=={(-1,skip(i)),(-2,U[i])}|{(-2,v)for v in star(i)}
        terms=[]
        for i,l in ((j,k),(k,j)):
            s=R(i,t); c=(K[i]+2,t); K0=(K[i],t); w=(W[i],t)
            sig=sub(t,i); x,y=a(t,r),a(t,l)
            # If the off-axis line in t is centred at r, then
            # delta_y(c)=0 and therefore P_y(c)=sigma(c)/3.
            assert (foot(c)&{n(t,r),a(t,j),a(t,k)})=={y}
            assert proj(c,y)==lin((3,P(c,y)),(-1,S(c,sig)))
            eq((beta,P(s,U[i])),(-beta,P(Qb(i),U[i])),(2,unit),(beta,S(s,sig)),
               (-gamma,P(c,x)),(-gamma,P(c,y)),(omega,P(w,x)),(omega,P(w,y)))
            eq((alpha,S(K0,sig)),(gamma,S(c,sig)),(-9,unit))
            eq((beta,S(s,sig)),(-alpha,S(K0,sig)),(-omega,S(w,sig)))
            terms.extend([(beta,P(s,U[i])),(-beta,P(Qb(i),U[i])),
                          (alpha,P(K0,x)),(4*alpha/3,S(K0,sig)),
                          (omega,S(w,sig)),(omega,P(w,x)),(omega,P(w,y)),
                          (-gamma/3,proj(c,y))])
        eq(*((a0,P(z0,a(t,r)))for i in (j,k)for a0,z0 in ((alpha,(K[i],t)),(gamma,(K[i]+2,t)))),(-9,unit))
        eq(*terms,(-11,unit))
    print('PASS all 24 orderings, B_t budget 18, transverse minimum identity, D support intersections')
    print('PASS local sum 9 and exact balance sum(U_i(R_it)-T_i+loss_i-delta_i/3)=11')

def scalar():
    # Exact coefficients in powers of D from constant term upwards.
    # d_r + 2d = (4D+5d)/3. The slack times D-4 is the stated quadratic.
    a=tuple(36*x-Q(4,3)*y-Q(5,3)*z for x,y,z in zip((-4,1,0),(0,-4,1),(0,-64,7),strict=True))
    assert a==(-144,148,-13)
    # Represent a+b sqrt(901) as a pair.
    def add(x,y):return x[0]+y[0],x[1]+y[1]
    def scale(a,x):return a*x[0],a*x[1]
    def mul(x,y):return x[0]*y[0]+901*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    D0=Q(74,13),Q(2,13)
    d0=Q(1108,65),Q(-8,65)
    ep=Q(93,5),Q(-3,5)
    assert add(add(scale(-13,mul(D0,D0)),scale(148,D0)),(-144,0))==(0,0)
    assert add(scale(4,D0),scale(5,d0))==(108,0)
    assert mul(D0,add(ep,(2,0)))==scale(2,d0)
    assert 30**2<901<Q(30017,1000)**2
    assert Q(1,2)<ep[0]+ep[1]*Q(30017,1000)<ep[0]+ep[1]*30<Q(5,8)
    print("PASS exact polynomial and endpoint (a,b) for a+b sqrt(901)",D0,d0,ep)

if __name__=='__main__':
    seven()
    census()
    graph_checks()
    row_checks()
    scalar()
