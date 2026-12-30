"""Finite slope and endpoint tests for the rational family."""
from pathlib import Path
import runpy, os, sys, platform, hashlib
from fractions import Fraction as Q
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
v=runpy.run_path(str(wd/'verify.py'))
high,design,nodes=map(v['r'].get,('high','design','nodes'))
P,law,obs,tv=map(v.get,('P','law','obs','tv'))
def witness(n,d,B):
    r=12 if d==1 else design(n,d,B)[0]
    def get(q):
        doc=high(n,d,B,P[0],q)
        return obs(law(doc['layers'][2][172]),0)
    if d==1:
        assert tv(get(P[0]),get(P[1]))==B
    else:
        r,lam,(h,R),(k,L)=design(n,d,B)
        _,_,_,F,w=v['params'](n,r)
        assert lam*((F+6)*R+(r+6)*L)==B*w
        x=Q(1,10**18)
        a,b=get((1-x,x,0,0)),get((1-x,0,0,x))
        assert B*(1-Q(1,10**10))<=tv(a,b)/x<=B
    print('PASS target',n,d,B,'supplement',r)
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
for f in (Path(__file__),wd/'construct.py'):print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
for n in (188,189):
    for B in (Q(1,3),Q(539,563)if n==188 else Q(139,145)):witness(n,1,B)
    for d,B in ((2,Q(9,2)),(3,Q(21,2)),(4,Q(19)),(7,Q(58)),(12,Q(172)),(47,Q(2684)if n==188 else Q(26885,10))):
        witness(n,d,B)
    for d in (2,3,7):
        try:design(n,d,Q(2*d*d))
        except ValueError as e:assert 'above'in str(e)
        else:raise AssertionError
for d in (1,2,3,4,5,12,23,56):
    _,rho,Rhi=next(nodes(d))
    assert 0<=Rhi-rho<Q(1,100)
    print('PASS brackets',d,round(float(rho),8),round(float(Rhi),8))
