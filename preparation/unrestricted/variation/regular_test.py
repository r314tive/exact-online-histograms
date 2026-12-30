"""Check the two selectors, their sharp examples and decoded optimal machines."""
from pathlib import Path
from fractions import Fraction as Q
from random import Random
from itertools import permutations
import sys,runpy
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
F=runpy.run_path(str(home/'fixtures.py'))
stable=runpy.run_path(str(home/'stable.py'))
env=stable['env']
audit=stable['audit']
def prof(*a):return tuple(Q(x,sum(a))for x in a)
def test(samples=True):
    n=decoded=count=0
    def check(points,target=None,mode=None,force=None):
        nonlocal n,decoded,count
        doc=env['certificate'](points)
        allpts=range(len(points))
        rows=(allpts if samples else () if force is None else force)
        out,ratio=audit(points,doc,rows,adjust=mode!='average',raw=mode=='original')
        if target is not None:assert ratio==target,(target,ratio)
        n+=len(points)*(len(points)-1)//2
        decoded+=len(out)
        count+=1
    def fixed(P):return [(p,env['bar'])for p in P]
    order=fixed(sorted(set(permutations(prof(5,2,1,0))))+
                [prof(1,3,2,2),prof(2,2,2,2)])
    check(order,Q(8,9),'original',range(24,26))
    check(order)
    tri=fixed([tuple(Q(1+int(i==j),5)for i in env['I'])for j in (1,2,3)])
    check(tri,Q(16,27),force=range(3))
    edge=fixed([prof(0,1,0,0),prof(3,5,0,0)])
    check(edge,Q(2,3),'average',range(2))
    check(edge,Q(16,27),force=range(2))
    for label,expected,P,mixed in F['designs']():
        pts=F['pairs'](P,mixed)
        check(pts)
    print('PASS two sharp examples for prescribed selectors and the three-cycle')
    rng=Random(311014)
    def draw():
        d=tuple(rng.randrange(9) for _ in range(4))
        return prof(*d) if sum(d) else env['bar']
    for rep in range(96):
        P=[draw() for _ in range(rng.randrange(2,9))]
        if rep%6==0:
            i,j=rng.sample(range(4),2)
            P=[tuple(Q((u==i)*k+(u==j)*(12-k),12) for u in range(4))
               for k in rng.sample(range(13),len(P))]
        q=draw()
        points=[(p,draw() if rep%2 else q) for p in P]
        points+= [points[0],(F['centroid'](P),points[0][1])]
        check(points,force=range(1) if rep%12==1 else ())
    print('PASS exact Lipschitz comparison',count,'families',n,'pairs',decoded,'machines')
if __name__=='__main__':test('--all' in sys.argv)
