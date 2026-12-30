"""Finite equalities and exact support checks for the two-event proof."""
import runpy, os, sys, platform
from pathlib import Path
assert __debug__
print(platform.platform(), platform.machine(), sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
wd=Path(__file__).resolve().parent
ctx=runpy.run_path(str(wd.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items()if not k.startswith('__')})
alpha,beta=Q(123,112),Q(69,56)
def info(z,c):return {v for a,v in sp[z] if a==c}
def ds(i,k,s):return lin(*((1,P((s,k),a(k,j))) for j in notin(i,k)))
for i in I:
    eq(*[(beta,P(Qb(i),V(i,b))) for b in notin(i)],
        (beta,P(Qb(i),U[i])),(beta,S(Qb(i),skip(i))),(-3,unit))
    eq(*[(beta,P(h(i),V(i,b))) for b in notin(i)],
        *[(beta,P(Qb(i),V(i,b))) for b in notin(i)],
        (-beta,mass(K[i]+1)),(12,unit))
    assert sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,d))for d in notin(i)}
    rs = [R(i,b)for b in notin(i)]
    assert set.intersection(*(info(z,-1) for z in rs))=={skip(i)}
    assert set.intersection(*(info(z,-2) for z in rs))=={U[i]}|{V(i,b)for b in notin(i)}
    for b in notin(i):
        z,v=R(i,b),V(i,b)
        assert info(z,i)=={U[i]} and info(z,b)<={V(i,u)for u in notin(i)}
        eq((beta,F(z,i,U[i])),(-2,unit))
        eq(*[(beta,F(z,b,V(i,u)))for u in notin(i)],(-2,unit))
        eq((beta,P(z,v)),(-beta,P(Qb(i),v)))
        eq((beta,F(z,b,v)),(-alpha,F(M(i),i,v)))
        eq((beta,F(z,b,v)),(-alpha,F((K[i],0),b,v)))
        eq((beta,P(Qb(i),U[i])),(-2,unit),(-beta,S(z,sub(b,i))),
           (-beta,P(z,U[i])),(-beta*Q(5,46),ds(i,b,W[i])),(beta*Q(15,46),ds(i,b,K[i]+2)))
        eq((alpha,F(M(i),i,v)),(beta,P(h(i),v)),(beta,P(h(b),v)),
           (beta,P(Qb(i),v)),(beta,P(Qb(b),v)),(-9,unit))
        # Skip alternatives on R(i,b) itself are possible, but the same D_i
        # also occurs on every R(i,j). Its only common skip misses this event.
        event={word(*V(i,u),b)for u in notin(i,b)}
        assert len(event)==2 and skip(i)not in event
        assert {k for c,k in sp[z] if c in (-2,b)and word(*k,b)in event}=={V(i,u)for u in notin(i,b)}
        y=word(*v,i)
        assert {(c,k) for c,k in sp[h(i)]if (c==-1 and k==y)or
                (c in (-2,i)and word(*k,i)==y)}=={(-2,v)}
print('PASS 4 row totals and 12 ordered pairs: residuals, support intersections, centre and edge identities, both events')
for i in I:
    pairs=list(permutations(notin(i),2))
    assert len(pairs)==6
    assert all(sum(a==j for a,k in pairs)==sum(k==j for a,k in pairs)==2 for j in notin(i))
    # Coefficients in the sum of the six D event differences, at e_k vs e_i.
    got=Counter()
    for j,k in pairs:
        for t in notin(i,j):
            got[k,t]+=1
            got[i,t]-=1
    assert got=={(k,t):(-4 if k==i else 2 if k==t else 1)for k in I for t in notin(i)}
    # Xi at a fixed k. Both terms vanish when j=k.
    for k in notin(i):
        got=Counter()
        for j in notin(i,k):
            got[k,j]+=1
            got[j,j]-=1
        assert got==Counter({(u,j):int(u==k)-int(u==j) for u in I for j in notin(i)})
print('PASS exact multiplicities for all orientations and fixed k')
for d,lp,lq in [(Q(7),Q(11,18),Q(3,122)),(Q(15,2),Q(11,21),Q(1,40)),
             (Q(23,3),Q(1,2),Q(9,358)),(Q(9),Q(23,54),Q(1,38)),(Q(92,7),Q(7,24),Q(21,682))]:
    assert lp==max(Q(11,6)/(d-4),Q(23,6)/d)
    assert lq==3/(4*(Q(75,2)-d))
    assert (lp<4/d)==(d>Q(96,13))
print('PASS rational arithmetic at all five tabulated points')
print('Rank reduction, supplier classification and column transfers are analytic inputs.')
