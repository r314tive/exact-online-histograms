"""An explicit test for making one prescribed index good.

The only inputs to the test are extrema. Units in test() follow
variation/envelope.py: input extrema times 8, edge lower bounds times 4.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import Counter
import random,sys,runpy,platform
if not __debug__:raise RuntimeError('Enable assertions')
home=Path(__file__).resolve().parent
env=runpy.run_path(str(home.parent/"variation"/"envelope.py"))
for key in ["E","I","e","rest","bar","unit"]:globals()[key]=env[key]
def test(i,marks):
    u,v,w=marks
    J=rest(i)
    A={j:max(Q(),1-sum(u[k] for k in rest(i,j))) for j in J}
    B={j:min(Q(1),v[e(i,j)]) for j in J}
    C={j:max(Q(),1-u[j])for j in J}
    T={j:w[j] for j in J}
    # K denotes the scaled total of all three lower bounds.
    lo=[Q(1),3-w[i],sum(A.values()),sum(C.values())/2]
    hi=[sum(B.values()),sum(T.values())/2]
    for j in J:
        k,h=rest(i,j)
        if A[j]>B[j]or C[j]>T[j]:return None
        if A[k]+A[h]>T[j]or B[k]+B[h]<C[j]:return None
        lo.extend([A[j]+C[j],C[k]+C[h]-B[j]])
        hi.extend([B[j]+T[j],T[k]+T[h]-A[j]])
    if max(lo)>min(hi):return None
    K=max(lo)
    bounds={j:(max(A[j],K-T[j]),min(B[j],K-C[j]))for j in J}
    return env['within'](bounds,K)
def realize(i,marks,L,P):
    u,v,w=marks
    z={(r,c,s):Q()for r in I for c in I for s in rest(r)}
    for c in rest(i):
        z[i,c,c]=L[c]
        b={j:(Q(),min(L[j],u[j]))for j in rest(i,c)}
        for j,t in env['within'](b,1-L[c]).items():z[i,c,j]=t
    lo={f:(L[sum(f)-i]if i in f else Q())for f in E}
    hi={f:(3+lo[f]if i in f else Q(4))for f in E}
    family=[env['orient'](p,lo,hi,z) for p in P]
    active,good=env['check_family'](P,family)
    assert i in good
    return family
def compare(P,oracle=True):
    marks=env['summary'](P)
    u,v,w=marks
    theta=sum(w.values())/8
    possible=[]
    for i in I:
        L=test(i,marks)
        if oracle:
            keys,tags,rows=env["system"](*marks,[i])
            x,negative=env['feasible'](len(keys),rows)
            assert bool(L)==(x is not None),(i,P,marks,L,x)
        if L:
            possible.append(i)
            f=realize(i,marks,L,P)
            a,g=env['check_family'](P,f)
            assert theta>=Q(1,2)
            if theta<Q(3,4):assert g=={i}
    if theta==Q(1,2):
        assert possible==[j for j in I if w[j]==2 and sum(u[k]for k in rest(j))==1]
    if theta<Q(3,4):assert sum(u.values())<2
    return len(possible),theta
def families(full):
    spread=runpy.run_path(str(home/"spread.py"))
    for j in range(7):
        for k in range(7-j):
            a={2:Q(j,24),3:Q(k,24),4:Q(6-j-k,24)}
            P=spread["example"](a)
            yield P
            if full:
                for scale in [Q(-1,10**18),Q(1,10**18),Q(1,16),Q(1,10)]:
                    yield [tuple((1-abs(scale))*x+abs(scale)*(bar[i] if scale>0 else Q(h==i))
                                 for i,x in enumerate(p))for h,p in enumerate(P)]
    for j in range(14):
        s=Q(j,16)
        yield [tuple((1-s)*x+s*Q(h==i)for i,x in enumerate(bar))for h in range(4)]
    rng=random.Random(301726)
    for k in range(384 if full else 15):
        P=[]
        for i in range(4 if k%4 else rng.randrange(1,11)):
            a=[rng.randrange(10) for j in range(4)]
            if k%4:a[i]+=rng.randrange(20,120)
            if not sum(a):a[0]=1
            P.append(tuple(Q(x,sum(a))for x in a))
        yield P
def main(full):
    print(platform.platform(),sys.version)
    hist=Counter()
    for P in families(full):
        g,t=compare(P)
        hist[(int(t*4),g)]+=1
    print("counts by floor(4 theta), number of individually feasible indices",sorted(hist.items()))
    print("PASS",sum(hist.values()),"families,",4*sum(hist.values()),"one-index exact comparisons")
if __name__=="__main__":main("--full"in sys.argv)
