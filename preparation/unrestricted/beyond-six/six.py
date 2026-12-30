"""Forced rank-six root under the structural square. No candidate read.
The physical face checks use the same fixed machine as check.py.
"""
from pathlib import Path
import runpy, os, sys
assert __debug__
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
gamma,omega=Q(45,112),Q(15,112)
def face():
    for i,r in permutations(I,2):
        N,Z,Y0,P0=(K[i],0),(K[i]+2,0),(W[i],0),(K[i]+1,0)
        G,T,V0,u,si=(K[i],r),(K[i]+2,r),(W[i],r),U[i],skip(i)
        sig=sub(r,i)
        def local(z):return lin(*[(1,P(z,a(r,x)))for x in notin(r,i)])
        # beta_i <= 47/8, both individual corrected preparations <= 6.
        eq((beta,P(R(i,r),u)),(-beta,P(Qb(i),u)),(-Q(47,8),unit),
           *((gamma/4,P((K[i]+s,r),u)) for s in (3,4,5)),
           (omega/4,S(V0,sig)),(omega/4,local(V0)))
        eq((2,unit),(beta,P(R(i,r),u)),(-beta,P(Qb(i),u)),(beta,S(R(i,r),sig)),
           (-gamma,local(T)),(omega,local(V0)))
        for x in notin(i,r):
            v=a(r,x)
            eq((-12,unit),(2*gamma,P(T,v)),(alpha,P(G,v)),(beta,P(R(i,r),v)),(-omega,P(V0,v)))
            assert proj(T,v)==lin((3,P(T,v)),(-1,S(T,sig)))
            assert proj(G,v)==lin((3,P(G,v)),(-1,S(G,sig)),(-2,S(G,dbl(r,x))))
            assert set(combinations(dbl(r,x),4))&shared=={word(0,0,r,x)}
        assert foot(G)&edges(r)==foot(T)&edges(r)=={n(r,i)}|{a(r,x)for x in notin(i,r)}
        eq((alpha,S(G,sig)),(gamma,S(T,sig)),(-9,unit))
        # Global E: central row, edge sum, skip cancellation, active sum.
        eq((alpha,S(N,si)),(beta,P(P0,u)),(omega,S(Y0,si)),(6,unit),
           *((omega,P(Y0,v)) for v in star(i)),*((-gamma,P(Z,v)) for v in star(i)),(-beta,P(Qb(i),u)))
        v=V(i,r)
        eq((alpha,P(N,v)),(alpha,P((K[r],0),v)),(gamma,P(Z,v)),(gamma,P((K[r]+2,0),v)),
           (alpha,F(M(i),i,v)),(-9,unit))
        eq((beta,S(P0,si)),(-9,unit),(gamma,S(Z,si)),(-omega,S(Y0,si)),(-beta,S(Qb(i),si)))
        eq((beta,P(P0,v)),(alpha,P(N,v)),(2*gamma,P(Z,v)),(-omega,P(Y0,v)),
           (-beta,P(R(i,r),v)),(-12,unit))
        assert not shared0(Z)-star(i)
        assert not shared0(R(i,r))-star(i)
        assert all(proj(Z,p)==lin((3,P(Z,p)),(-1,S(Z,si))) for p in star(i))
    print("PASS 12 ordered pairs, both local preparation bounds, support of confined coefficients, global E and W identities")
def weights():
    for r,t,j,k in permutations(I):
        c={r:2,t:2,j:1,k:1}
        def price(i,l):return 2 if t in (i,l) else int(r not in (i,l))
        assert sum(price(i,l)*(9-2*int(j in (i,l)))for i,l in combinations(I,2))==57
        d={(i,l):c[i]-price(i,l) for i,l in permutations(I,2) if c[i]!=price(i,l)}
        assert d=={(r,j):2,(r,k):2,(j,r):1,(k,r):1,(j,t):-1,(k,t):-1}
        for i in [j,k]:
            for h0 in notin(i):
                assert not {V(r,j),V(r,k)}<=shared0(R(i,h0))
    print("PASS all 24 orderings, only two negative coefficients in E and pair absent on non-root R")
def counting():
    ntest=0
    for A0 in [set(),{0},{1},{2}]:
        for mask in range(8):
            N0={i for i in range(3) if mask>>i&1}
            centers=N0|{i for i in range(3) if A0-{i}}
            cost=6-len(N0)-len(A0)+len(centers)+int(len(N0)>=2)
            assert cost>=6
            ntest+=1
    print("PASS",ntest,"root off-axis patterns with at most one a coordinate")
def scalars():
    # zeta=1+v-n, q=2+v-n-w. Compare the coefficients of
    # 1, n, w, v in 2*x*n+x*w+y*q+x*zeta+c_l*w+c_r*q+c_l*n+2*c_l
    # vs a*(2+n+w)+b*q-x*(1-v).
    for a0,b0,x0,y0 in ((int(i==j) for i in range(4)) for j in range(4)):
        cl,cr=a0-x0,b0-y0
        assert (2*y0+x0+2*cr+2*cl,2*x0-y0-x0-cr+cl,x0-y0+cl-cr,y0+x0+cr)==(
            2*a0+2*b0-x0,a0-b0,a0-b0,b0+x0)
    lo=Q(103,10); eps=Q(5,8)
    assert 2-eps/2-Q(23,48)-Q(3,4)>0
    assert (14+7)*(1+eps)/2 < 3*lo-8
    assert 2*lo-5>0
    floor0=lo*(3+10*(lo-10)/(lo-4))
    assert floor0-Q(25)-Q(47,8)>4
    assert floor0+8*lo-98>20
    print("PASS exact residual coefficients")
    print("PASS lower bounds for beta_j, beta_k, weighted sum and beta_t",
        floor0-25-Q(47,8),floor0+8*lo-98,(floor0+8*lo-109)/2)
if __name__=='__main__':
    face()
    weights()
    counting()
    scalars()
