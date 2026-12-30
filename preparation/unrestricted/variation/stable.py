"""Choose terminal answers with a uniform Lipschitz bound at minimum price."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from contextlib import redirect_stdout
import sys,runpy,argparse,json
if not __debug__:raise SystemExit('enable assertions')
where=Path(__file__).resolve().parent
models=runpy.run_path(str(where/'machines.py'))
env=models['env']
tools=runpy.run_path(str(where/'regular.py'))
def dist(a,b):
    return sum(abs(x-y)for x,y in zip(a,b,strict=True))/2
def tv(left,right):
    if left==right:return Q()
    a,b=Counter(dict(left)),Counter(dict(right))
    keys=a.keys()|b.keys()
    return max(sum(abs(a[k]-b[k])for k in keys if k[0]==c)/2 for c in range(5))
def audit(points,document,indices,adjust=True,raw=False):
    price,family=env['check'](points,document)
    P=[p for p,q in points]
    frozen=env['parse_name'](document['p']['fixed'])
    if raw:
        doc=document
    else:
        z,family,doc=tools['choose'](P,document,env)
        active,good=env['check_family'](P,family)
        assert all(y[k]>=v for x,y in family for k,v in z.items())
        assert active==set(env['I'])-set(frozen)
        assert 3*len(active)-len(active&good)==document['p']['price']
        assert set(env['parse_name'](doc['p']['group']))<=good
    H,symmetric,perm=models['constants'](doc)
    rebalance=adjust and len(frozen)==1 and not raw
    t0=None
    signatures=[]
    variable=set()
    samples={}
    bound=Q(8,9)if raw else Q(16,27) if rebalance else Q(2,3)
    for pos,((p,q),(x,y))in enumerate(zip(points,family,strict=True)):
        labs,T=models['make'](y,q,H,symmetric,perm)
        if rebalance:
            labs=tools['rebalance'](labs,p,y,frozen,H,perm,models['model'])
            models['valid'](labs,T)
        if t0 is None:t0=T
        assert t0==T
        sig={j:models['bare'](a)for j,a in labs.items()}
        if signatures:
            assert set(sig)==set(signatures[0])
            variable.update(j for j in labs if sig[j]!=signatures[0][j])
        signatures.append(sig)
        if pos in indices:
            v=models['encode'](labs,T)
            models['published']['verify'](v,p,q,len(labs))
            samples[pos]=v
    assert len(variable)==price and set(indices)==set(samples)
    ratio=Q()
    for i,j in combinations(range(len(points)),2):
        denom=max(dist(a,b) for a,b in zip(points[i],points[j],strict=True))
        num=max((tv(signatures[i][k],signatures[j][k])for k in variable),default=Q())
        assert num<=bound*denom,(price,i,j,num,denom,bound)
        if denom:ratio=max(ratio,num/denom)
    print('PASS stable',price,'width',len(labs),'pairs',len(points)*(len(points)-1)//2,
          'max ratio',ratio,'bound',bound,'decoded',len(samples),flush=True)
    return samples,ratio

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=Path,help='nonempty JSON array of [p,q] pairs')
    parser.add_argument('--check',type=Path,help='load a price certificate instead of solving')
    parser.add_argument('--emit',type=int,help='output the machine at this zero-based position')
    a=parser.parse_args()
    with redirect_stdout(sys.stderr if a.emit is not None else sys.stdout):
        points=env['profiles'](json.loads(a.points.read_bytes()))
        if a.emit is not None and not 0<=a.emit<len(points):parser.error('position outside the parameter set')
        doc=env['certificate'](points) if not a.check else json.loads(a.check.read_bytes(),object_pairs_hook=env['unique'])
        samples,_=audit(points,doc,range(len(points)) if a.emit is None else [a.emit])
    if a.emit is not None:sys.stdout.buffer.write(samples[a.emit])

if __name__=='__main__':main()
