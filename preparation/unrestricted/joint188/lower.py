"""Finite bridge for the 188 lower bound. No attaining table is loaded.
Input is the already-established exposed face and its exact elimination."""
from pathlib import Path
import runpy, os, sys, platform
assert __debug__
print(platform.platform(), platform.machine(), sys.version, "nice", (os.nice(0) if hasattr(os,'nice') else 'n/a'))
wd=Path(__file__).resolve().parent
ctx=runpy.run_path(str(wd.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items()if not k.startswith('__')})
alpha,beta=Q(123,112),Q(69,56)
def tags(s,c):return {v for a,v in sp[s] if c==a}
def skipfree(z,j):
    return S(z,skip(j))
for j in I:
    N=(K[j],0)
    hJ=h(j)
    qj=Qb(j)
    assert hJ in pure
    assert tags(hJ,-1)=={skip(j)}
    assert tags(hJ,-2)=={V(j,i)for i in notin(j)}|{U[j]}
    assert all(not tags(B(j),c)&shared for c in A)
    assert not tags(B(j),-2)&{V(j,i)for i in notin(j)}
    eq((beta,skipfree(qj,j)),(beta,skipfree(hJ,j)),(-9,unit))
    eq(*[(beta,P(qj,V(j,i)))for i in notin(j)],(beta,P(qj,U[j])),(beta,skipfree(qj,j)),(-3,unit))
    eq(*[(beta,P(hJ,V(j,i)))for i in notin(j)],*[(beta,P(qj,V(j,i)))for i in notin(j)],
        (-beta,mass(K[j]+1)),(12,unit))
    common=set.intersection(sp[N],*(sp[R(j,i)]for i in notin(j)))
    assert {(c,w)for c,w in common if c<0}=={(-1,skip(j)),(-2,U[j])}|{(-2,V(j,i))for i in notin(j)}
    for i in notin(j):
        z,v=R(j,i),V(j,i)
        assert tags(z,j)=={U[j]}
        assert all(not tags(z,c)&{word(0,0,0,b)for b in I} for c in A)
        eq((beta,F(z,j,U[j])),(-2,unit))
        eq((beta,P(z,v)),(-beta,P(qj,v)))
        eq((beta,F(z,i,v)),(-alpha,F(M(j),j,v)))
        eq((beta,F(z,i,v)),(-alpha,F(N,i,v)))
        eq((alpha,F(M(j),j,v)),(beta,P(hJ,v)),(beta,P(h(i),v)),(beta,P(qj,v)),(beta,P(Qb(i),v)),(-9,unit))
        eq((beta,skipfree(z,j)),(-beta,skipfree(qj,j)),(-alpha,skipfree(B(i),j)))
        eq((1,proj(z,v)),(-3,P(z,v)),(1,skipfree(z,j)))
        assert {(c,w) for c,w in sp[z] if (c==-1 and w==skip(j)) or
                (c in (-2,i) and word(*w,i)==skip(j))}=={(-1,skip(j)),(-2,v),(i,v)}
        assert foot(z)&shared=={V(j,b)for b in notin(j)}
        for r in notin(j):
            assert all(not {V(r,b),V(r,c)}<=tags(z,-2)for b,c in combinations(notin(r),2))
            assert not skipfree(h(r),j)
print('PASS h,Q row sums, S(h)+S(Q), 12 R/N edge, residual and R skip identities')
print('PASS observed event 0U_j at c=i, R supports, B excludes F on shared old parts, h_r excludes other skips')
# Confirm strict Y from beta*A_j<2 with the same scaling as in the main proof.
for j,i in permutations(I,2):
    def Yat(s):return lin(*[(1,P((s,i),word(0,i,i,x)))for x in notin(j,i)])
    eq((beta,P(Qb(j),U[j])),(-2,unit),(-beta,S(R(j,i),sub(i,j))),(-beta,P(R(j,i),U[j])),
       (-beta*Q(5,46),Yat(W[j])),(beta*Q(15,46),Yat(K[j]+2)))
print('PASS all 12 strictness identities on the exposed face')
print('Rank classification, finite decoder-recovery and price arguments are analytical inputs.')
