"""Check actual machines at selected rational p,q using the original profile checker."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,runpy,os,platform,time
from itertools import product, permutations
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
r=runpy.run_path(str(wd/'construct.py'))
c=runpy.run_path(str(wd.parent/'stop-seven/blocks.py'))
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
for f in (Path(__file__),wd/'construct.py',wd.parent/'stop-seven/blocks.py'):
    print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
P=tuple(tuple(Q(i==j) for i in range(4)) for j in range(4))
bar=(Q(1,4),)*4
m=tuple(Q(i,10)for i in range(1,5))
cnt=0
for n in (188,189):
    for d,B in ((1,Q(539,563)if n==188 else Q(139,145)),(2,Q(9,2))):
        cols=None; allmoves=set();witness=set()
        for q in (P[0],P[1],bar,m):
            obs=[]
            for p in P:
                x,y=p[1]*(q[0]-q[1]),p[3]*(q[2]-q[3])
                doc=r['high'](n,d,B,p,q,x,y)
                if cols is None:cols=doc['layers'][:2]
                assert cols==doc['layers'][:2]
                f=c['verify_one'](doc,p,q,True)
                cnt+=1
                obs.append(f)
                if not x and not y:assert doc==r['high'](n,d,B,p,q)
            changed=set().union(*(c['c']['s']['distance'](a,b)for a,b in permutations(obs,2)))
            assert len(changed)==(14 if q==bar else 18)
            allmoves.update(changed)
            if not witness:witness=obs[0]
            allmoves.update(c['c']['s']['distance'](witness,obs[0]))
        assert len(allmoves)==21
        print('PASS decoded',n,d,B,'slice 14 and 18, product 21',cnt,flush=True)
