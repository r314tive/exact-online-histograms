"""Verify disjoint open caps on the relative interior of each convex hull."""
from pathlib import Path
from itertools import permutations
import runpy
fixtures=runpy.run_path(str(Path(__file__).with_name('fixtures.py')))
globals().update({k:v for k,v in fixtures.items() if not k.startswith('_')})
def det(rows):
    return sum((-1)**sum(a>b for a,b in choose(r,2))*rows[0][r[0]]*rows[1][r[1]]*rows[2][r[2]]*rows[3][r[3]]
               for r in permutations(range(4)))
def open_caps(P,cost,ratio=3):
    assert min(map(min,P))>0 and any(det(R) for R in choose(P,4))
    assert ratio>2
    t=summary(P)
    assert cost==check(pairs(P,False),certificate(pairs(P,False)))[0]
    assert check(pairs(P+[bar],True),certificate(pairs(P+[bar],True)))[0]==cost+8
    for i in range(len(P)):
        W=P[:i]+P[i+1:]
        t2=summary(W)
        raised=tuple({d:x+(new[d]-x)/ratio for d,x in mark.items()} for mark,new in zip(t,t2))
        inc=[(j,d) for j in range(3) for d in t[j] if t2[j][d]>t[j][d]]
        assert inc
        for G in choose(I,13-cost):
            k,_,L=system(*raised,G)
            x,proof=feasible(len(k),L)
            if x is not None:
                verify(len(k),L,x,proof)
                print('CAP',cost,i,inc,'group',G,flush=True)
                break
        else:raise AssertionError((cost,i,inc))
    print('PASS open',cost,len(P),'disjoint caps, ratio',ratio,flush=True)

if __name__=='__main__':
    open_caps(optimal10(),10)
    open_caps(strict10(),10)
    open_caps(strict11(),11)
    open_caps(large(),12)
    open_caps(seven(),9)
