"""Finite bridge from common/rows.py. Does not read the attaining tables.
The 14-label classification, the signed transfer, q-capacity, strict190,
the width-188 budget and the incidence theorem remain analytic inputs.
"""
from pathlib import Path
import runpy, os, sys, platform
if not __debug__:raise SystemExit('run python3 -IBS lower.py')
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
base_dir=Path(__file__).resolve().parent
env=runpy.run_path(str(base_dir.parent/'common'/'rows.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
alpha,beta,gamma=Q(123,112),Q(69,56),Q(45,112)
def info(branch,input):return {v for x,v in sp[branch] if x==input}
def G(i,j):
    v=V(i,j)
    return lin((beta,P(h(i),v)),(beta,P(Qb(i),v)))
def yr(i,j,s):
    return lin(*[(1,P((s,j),word(0,j,j,k)))for k in notin(i,j)])
for i in I:
    N,Zi=(K[i],0),(K[i]+2,0)
    assert sp[Zi]==sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,d))for d in notin(i)}
    eq((alpha,S(N,skip(i))),(gamma,S(Zi,skip(i))),(-9,unit))
    eq(*[(1,G(i,j))for j in notin(i)],(-beta,mass(K[i]+1)),(12,unit))
    eq(*[(beta,P(Qb(i),V(i,j)))for j in notin(i)],(beta,S(Qb(i),skip(i))),(beta,P(Qb(i),U[i])),(-3,unit))
    eq(*[(1,G(j,i))for j in notin(i)],*((alpha,F(M(i),i,V(i,j)))for j in notin(i)),(-alpha,mass(K[i])),(9,unit))
    common=set.intersection(sp[N],*(sp[R(i,j)]for j in notin(i)))
    assert {(c,v)for c,v in common if c<0}==sp[h(i)]
    for j in notin(i):
        z=R(i,j)
        v=V(i,j)
        eq((1,G(i,j)),(1,G(j,i)),(alpha,F(M(i),i,v)),(-9,unit))
        eq((beta,F(z,i,U[i])),(-2,unit))
        eq((beta,F(z,j,v)),(-alpha,F(N,j,v)))
        eq((beta,F(z,j,v)),(-alpha,F(M(i),i,v)))
        eq((beta,P(z,v)),(-beta,P(Qb(i),v)))
        eq((1,proj(z,v)),(-3,P(z,v)),(1,S(z,skip(i))))
        eq((beta,S(z,skip(i))),(-beta,S(Qb(i),skip(i))),(-alpha,S(B(j),skip(i))))
        eq((beta,P(Qb(i),U[i])),(-2,unit),(-beta,S(z,sub(j,i))),
           (-beta,P(z,U[i])),(-beta*Q(5,46),yr(i,j,W[i])),(beta*Q(15,46),yr(i,j,K[i]+2)))
        assert info(z,i)=={U[i]}
        assert not any(word(0,0,0,k)in info(z,b) for k in I for b in A)
        assert not any({V(r,b),V(r,c)}<=info(z,-2)for r in notin(i)for b,c in combinations(notin(r),2))
        assert not any({V(r,b),V(r,c)}<=info(N,-2)for r in notin(i)for b,c in combinations(notin(r),2))
        # Verify the scalar W_i and both complementary old parts at input j.
        assert word(*v,j)==skip(i) and word(*U[i],j)!=skip(i)
        assert info(z,j)<={V(i,k)for k in notin(i)}
        eq(*[(beta,F(z,j,V(i,k)))for k in notin(i)],(-2,unit))
        y={word(*V(i,k),j)for k in notin(i,j)}
        assert len(y)==2 and not y&{skip(i),word(*U[i],j)}
        assert {(c,w)for c,w in common if c in (-2,j)and word(*w,j)in y}=={
               (c,V(i,k))for c in (-2,j)for k in notin(i,j)}
        eq(*[(beta,F(z,j,V(i,k)))for k in notin(i,j)],(alpha,F(M(i),i,v)),(-2,unit))
print('PASS G rows/columns/edges, common R,N supports, skips and slack, 12 ordered pairs')
print('PASS W_i and complementary two-histogram event on D_i, weights of both residuals')
assert Q(896,41)*alpha-9-6==9 and Q(896,41)*alpha-9-2==13
assert Q(1792,23)*beta-48==48
# Formal oriented summation with indeterminate masses. For each ordering
# of T, replace the endpoint values by b_ij - v_ji(e_i). The middle
# (nonincident) edge at e_j has total 2+b_ik.
def unitv(*key):return {key:Q(1)}
def formal(*terms):
    out=Counter()
    for a,z in terms:
        for k,q in z.items():out[k]+=a*q
    return {k:x for k,x in out.items()if x}
def bb(i,j):return unitv('b',*sorted((i,j)))
def vv(i,j):return unitv('v',i,j)
for r,t,j,k in permutations(I):
    T=notin(r)
    left=formal((6,unitv('one')),(1,bb(t,k)),(1,vv(t,j)),(1,vv(k,j)),
                *[(-1,bb(i,l))for i in (t,k)for l in T-{i}],
                *[(1,vv(l,i))for i in (t,k)for l in T-{i}])
    right=formal((6,unitv('one')),*[(-1,bb(i,l))for i,l in combinations(T,2)],
                 *[(1,vv(i,l))for i,l in permutations(T,2)])
    assert left==right
print('PASS E_tj+E_kj = 6 - sum b + sum directed v_ab(e_b) in all 24 orientations')
assert (Q(2)-Q(2,3))/3==Q(4,9)>Q(2,5)
assert Q(15,2)/Q(19,4)-1==17/Q(19,4)-3==Q(11,19)
print('PASS nonpure endpoint comparison and the knot at d=19/4')
