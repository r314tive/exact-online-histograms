from pathlib import Path
import runpy
from time import monotonic
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'envelope.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_')})
def profile(t):
    p=tuple(map(int,t))
    return tuple(Q(a,sum(p)) for a in p)
def triples():
    for value,words in enumerate(('0410 0302 2111','1100 2011 0211',
                                  '1001 1100 0111','1001 1100 0101'),9):
        for delta in [Q(0),Q(1,32)]:
            yield value,[tuple(x*(1-delta)+delta/4 for x in profile(t)) for t in words.split()]
def large():
    rows=[(16,262,261,261),(262,16,261,261),(257,257,29,257),(257,257,257,29),
          (658,38,52,52),(38,658,52,52),(34,34,691,41),(34,34,41,691),
          (22,23,377,378),(23,372,33,372),(23,372,372,33),(372,23,33,372),(372,23,372,33)]
    assert {sum(t) for t in rows}=={800}
    return list(map(profile,rows))
def solve(P,G):
    a=summary(P)
    keys,names,A=system(*a,G)
    sol,cert=feasible(len(keys),A)
    if sol is not None:
        family=[orient(p,*unroll(G,keys,sol)) for p in P]
        active,good=check_family(P,family)
        assert set(G)<=good
        return good
    return None

def exact(P):
    return min(12-n for n in range(5) for G in choose(I,n) if solve(P,G)!=None)
if __name__=='__main__':
    start=monotonic()
    for val,P in triples():
        assert easy(*summary(P))[0] is None
        a=exact(P)
        assert val==a,(val,a)
        assert all(easy(*summary(pair))[0]==8 for pair in choose(P,2))
        print('PASS triple',val,'all pair costs 8')
    P=large()
    assert exact(P)==12
    print('PASS 13 points')
    for i in range(len(P)):
        W=P[:i]+P[i+1:]+[bar]
        v=exact(W)
        assert v<12
        print('PASS deletion',i,'maximal price',v)
    print('PASS',monotonic()-start,'s')
