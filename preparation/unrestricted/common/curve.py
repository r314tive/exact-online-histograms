"""Sharp witnesses and replay at every prescribed transition price."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations, permutations
from collections import Counter
import sys,runpy,json,hashlib
if not __debug__:raise RuntimeError('Enable assertions')
home=Path(__file__).resolve().parent
cx=runpy.run_path(str(home/"choice.py"))
for key in ["env","construct","bar","unit","I","rest","profile_stats","ideal"]:
    globals()[key]=cx[key]
def Z(i):return tuple(Q(int(j!=i),3) for j in I)
def low(i,j):return tuple(Q(1 if k in(i,j)else 4,10)for k in I)
def families():
    yield 8,[(Q(),Q(1,2),Q(1,2),Q()),(Q(1,2),Q(1,4),Q(1,4),Q())]
    yield 10,[(Q(),Q(),Q(1,2),Q(1,2)),Z(3),Z(4)]
    yield 11,[low(1,2),low(1,3),Z(2),Z(3),Z(4)]
    yield 12,[low(1,2),low(3,4),*map(Z,I)]
def signature(points):
    P=[p for p,q in points]
    eps=int(len({q for p,q in points})>1)
    return tuple(ideal(P,eps,n)for n in range(190,195))
def bad(P):
    u,v,w=env['summary'](P)
    return {f for f in env['E']if v[f]+sum(u[i]for i in env['comp'](f))<2}
def sharp(points,b,mixed):
    n=len(points)
    target=signature(points)
    assert target==tuple(max(b,202-k)+8*mixed for k in range(190,195))
    sizes=[n]*5
    count=0
    for z in range(1,n):
        for sub in combinations(points,z):
            tst=signature(sub)
            assert all(x<=y for x,y in zip(tst,target))and tst!=target
            for i in range(5):
                if tst[i]==target[i]:sizes[i]=min(sizes[i],z)
            count+=1
    assert sizes==[2 if b<=202-k else n for k in range(190,195)]
    print("PASS sharp",b,mixed,"points",n,"proper subfamilies",count,"minimum sizes",sizes)
def separation(P,b):
    E=bad(P)
    assert E=={8:set(),10:{(1,2)},11:{(1,2),(1,3)},12:{(1,2),(3,4)}}[b]
    if b==10:
        for p in P:
            items=(p[0]+p[1],p[2],p[3])
            assert min(a+b for a,b in combinations(items,2))>=Q(1,3)
    if b>=11:
        for i,j in E:
            for p in P:
                if p!=low(i,j):assert p[i-1]+p[j-1]>=Q(1,3)
                for k in rest(i,j):
                    if p!=Z(k):assert p[k-1]>=Q(1,10)
    print("PASS convex separation data",b,sorted(E))
def run(full):
    hist=Counter()
    def replay(points,cap,price,width,ordno):
        sel=None if full else [0] if ordno==0 else []
        samples,record=construct(points,cap,sel)
        assert record["width"]==width and record["price"]==price
        hist["groups"]+=1
        hist["decoded"]+=len(samples)
        hist["laws"]+=len(points)
        hist["pairs"]+=record["pairs"]
    for b,P in families():
        separation(P,b)
        for q in (0,1):
            points=[(p,bar)for p in P]
            if q:
                if b==8:points[-1]=(P[-1],unit(4))
                else:points.append((bar,unit(4)))
            sharp(points,b,q)
            for pos,n in enumerate(range(190,195)):
                replay(points,n,max(b,202-n)+8*q,min(n,202-b),pos)
            if b==8:replay(points,None,8+8*q,191,0)
    for p,n in [(unit(1),185),(bar,186)]:
        pts=[(p,q)for q in (bar,unit(1))]
        replay(pts,None,8,n,0)
        replay(pts,198,8,190,0)
        replay(pts[:1],None,0,n,0)
        replay(pts[:1],190,0,190,0)
    print("PASS curve",dict(hist))
if __name__=="__main__":run("--full"in sys.argv)
