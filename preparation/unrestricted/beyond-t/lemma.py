"""Finite equalities used by the conditional ceiling, independently of the upper search."""
from pathlib import Path
import runpy, os, sys
from fractions import Fraction as Q
wd=Path(__file__).resolve().parent
assert __debug__
env=runpy.run_path(str(wd.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
gamma,omega=Q(45,112),Q(15,112)
def Nx(i):return K[i],0
def Zx(i):return K[i]+2,0
def Px(i):return K[i]+1,0
def Wx(i):return W[i],0
def Yx(z,i,r):
    return lin(*[(1,P(z,a(r,x)))for x in notin(i,r)])
def audit():
    for i,r in permutations(I,2):
        N,Pr,Z0,w=Nx(i),Px(i),Zx(i),Wx(i)
        D,C,J,L=(K[i],r),(K[i]+2,r),(W[i],r),R(i,r)
        u=U[i];sig=sub(r,i)
        eq((beta,P(L,u)),(-beta,P(Qb(i),u)),(-Q(47,8),unit),
           *((gamma/4,P((K[i]+s,r),u))for s in (3,4,5)),
           (omega/4,S(J,sig)),(omega/4,Yx(J,i,r)))
        eq((beta,P(L,u)),(-beta,P(Qb(i),u)),(beta,S(L,sig)),(2,unit),
           (-gamma,Yx(C,i,r)),(omega,Yx(J,i,r)))
        eq((alpha,S(D,sig)),(gamma,S(C,sig)),(-9,unit))
        eq((beta,S(L,sig)),(-omega,S(J,sig)),(-alpha,S(D,sig)))
        assert all(z in all854 for z in [D,C])
        assert not any((foot(D)|foot(C))&edges(m)for m in notin(r))
        assert not shared0(C)
        assert not any(foot(z)&edges(r)for z in [h(i),B(i),h(r),B(r),H])
        assert (foot(C)&edges(r))=={n(r,i)}|{a(r,x)for x in notin(i,r)}
        assert (foot(D)&edges(r))=={n(r,i)}|{a(r,x)for x in notin(i,r)}
        assert proj(C,n(r,i))==lin((-1,S(C,sig)))
        assert proj(D,n(r,i))==lin((-1,S(D,sig)))
        eq((alpha,S(N,skip(i))),(beta,P(Pr,u)),(omega,S(w,skip(i))),
           *((omega,P(w,v))for v in star(i)),*((-gamma,P(Z0,v))for v in star(i)),
           (-beta,P(Qb(i),u)),(6,unit))
        v=V(i,r)
        eq((alpha,P(N,v)),(alpha,P(Nx(r),v)),(gamma,P(Z0,v)),(gamma,P(Zx(r),v)),(alpha,F(M(i),i,v)),(-9,unit))
        eq((beta,P(Pr,v)),(alpha,P(N,v)),(-beta,P(Qb(i),v)),(2*gamma,P(Z0,v)),(-omega,P(w,v)),(-12,unit))
        eq((alpha,S(N,skip(i))),(gamma,S(Z0,skip(i))),(-9,unit))
        eq((beta,S(Pr,skip(i))),(-alpha,S(N,skip(i))),(-omega,S(w,skip(i))),(-beta,S(Qb(i),skip(i))))
        for x in notin(r,i):
            v=a(r,x)
            eq((2*gamma,P(C,v)),(alpha,P(D,v)),(beta,P(L,v)),(-omega,P(J,v)),(-12,unit))
            assert proj(C,v)==lin((3,P(C,v)),(-1,S(C,sig)))
            assert proj(D,v)==lin((3,P(D,v)),(-1,S(D,sig)),(-2,S(D,dbl(r,x))))
            assert not (foot(R(i,x))&edges(r))
        for x in notin(r):
            eq(*((gamma,P((K[i]+2,r),a(r,x)))for i in notin(r,x)),
               *((alpha,P((K[i],r),a(r,x)))for i in notin(r,x)),(-9,unit))
            eq(*((1,env['C'](r,i,a(r,x)))for i in notin(r,x)),(-1,unit))
    print('PASS 12 ordered pairs, local U <= T+47/8, single-coordinate 12, skip, slack, column sums and weighted N, P*, Z, W balances')
    for r in I:
        ars={a(r,x)for x in notin(r)}
        for w in cand:
            loc=set(combinations(w,4))&edges(r)
            sh=set(combinations(w,4))&shared
            if len(loc)>1 and loc&ars:
                assert not sh
                assert not any(set(combinations(w,4))&edges(i)for i in notin(r))
            if sh:assert not any(skipmat[w][sub(r,i)]for i in notin(r))
        for i in notin(r):
            assert all(not(foot((K[x],i))&edges(r))for x in I)
            for x in notin(r,i):
                z=(K[i],r)
                d=dbl(r,x)
                assert (-1,d)in sp[z]
                assert set(combinations(d,4))&shared=={word(0,0,r,x)}
    print('PASS 251 graph supports at all four roots, no mixed sigma on them, mixed a functionals kill the kernel, source exclusions')
    for marked in range(64):
        nbad={i for i in range(3)if marked>>(i+3)&1}
        abad={i for i in range(3)if marked>>i&1}
        cost=6-len(nbad)-len(abad)+int(len(nbad)>=2)
        for i in range(3):
            degree=len(abad-{i})
            cost+=int(bool(i in nbad or degree))+int(i in nbad and degree==2)
        assert cost>=6
    print('PASS all 64 incidence counts for the implication U_i > 4 at each nonroot => local rank >= 6')
    v=runpy.run_path(str(wd/'proof.py'))
    z=v['cut'];d=v['d'](z);e=2*d/z-2
    assert (28*z+5*d)/3-97>Q(79,4)
    assert (4*z+5*d)/3==Q(279,8)
    assert 0<e<Q(1,2) and d<14
    print('PASS exact arithmetic at the ceiling',z,d,e,'weighted lower minus 79/4',(28*z+5*d)/3-97-Q(79,4))
if __name__=='__main__':audit()
