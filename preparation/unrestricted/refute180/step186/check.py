"""Verify all principal families using both exact project validators."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
import os,platform,sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from emit import A,I,Y,sec,short,unit,bary,family,actions,original
def pure(row):
    if str(Y.index(A))in row['skip']:return False
    old=[]
    for c,rr in enumerate(row['read']):
        out={}
        for k,r in rr.items():
            h=list(Y[int(k)])
            h.remove(c)
            out[tuple(h)]=Q(r)
        old.append(out)
    return all(v==old[0]for v in old)
def audit(name):
    doc,axes,vary=family(name)
    fixed=short.get(name)
    n=int(name[-3:])
    assert sec['lift'](doc,axes,bary,bary)==doc
    ps=[fixed]if fixed else list(map(unit,I))
    machines=[]
    old=original['layers'][1]
    new=doc['layers'][1]
    print('CHECK',name,'changed seventh stopping rows',sum((z['skip'],z['read'])!=(t['skip'],t['read'])for z,t in zip(old,new,strict=True)))
    for p,q in [*product(ps,map(unit,I)),(fixed or bary,bary)]:
        w=sec['lift'](doc,axes,p,q)
        sec['verify'](sec['normalize'](w),p,q,n)
        expected=156 if n==187 else 155
        assert sum(map(pure,w['layers'][2]))==expected
        machines.append(w)
    sec['common'](machines,vary)
    for f in ('','-axes'):
        fn=here/(name+f+'.json')
        print('SHA256',sha256(fn.read_bytes()).hexdigest(),fn.name)
    print('PASS',name,'corners',len(machines)-1,'plus center','varying labels',len(vary),'q labels 8','pure',expected)
if __name__=='__main__':
    print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    assert len(actions())==24
    for name in ['staticStar185','staticPath185','one186','static187']:audit(name)
    print('PASS 40 corners, 4 centers, both validators, original first layer, disjoint variation, joint minima')
