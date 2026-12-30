"""Issue short singleton-p tables or uniform190 with its required common parts.

Usage: python3 -IBS bounds.py pair.json --emit 0
"""
from pathlib import Path
from contextlib import redirect_stdout
from itertools import combinations
from fractions import Fraction as Q
import runpy,sys,json,argparse
if not __debug__:raise SystemExit("enable assertions")
home=Path(__file__).resolve().parent
ns=runpy.run_path(str(home/'uniform.py'))
env=ns['env']
def short(points,doc,indices):
    prior=runpy.run_path(str(home.parent/'refute180'/'step186'/'emit.py'))
    price,_=env['check'](points,doc)
    assert len({p for p,q in points})==1 and doc['p']['price']==0
    sig0=layers=None
    samples={};changing=set();signatures=[]
    for i,(p,q)in enumerate(points):
        raw=prior['compute'](p,q)
        d=json.loads(raw)
        if i in indices:samples[i]=raw
        if layers is None:layers=d['layers'][:2]
        assert layers==d['layers'][:2]
        sig=[ns['output'](ns['decode'](a))for a in d['layers'][2]]
        if sig0 is None:sig0=sig
        changing.update(j for j,(a,b)in enumerate(zip(sig0,sig,strict=True))if a!=b)
        signatures.append(sig)
    assert len(changing)==price
    assert len(sig)==185+int(sorted(p)not in ([0,0,0,1],[0,0,Q(1,2),Q(1,2)]))
    for i,j in combinations(range(len(points)),2):
        numerator=max((ns['tv'](signatures[i][k],signatures[j][k])for k in changing),default=Q())
        assert numerator<=Q(6,25)*ns['dist'](points[i][1],points[j][1])
    print('PASS short width',len(sig),'price',price,'q bound 6/25')
    return samples
def solve(points,doc,indices):
    if len({p for p,q in points})==1:return short(points,doc,indices)
    return ns['audit'](points,doc,indices)[0]
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=Path)
    parser.add_argument('--check',type=Path)
    parser.add_argument('--emit',type=int)
    args=parser.parse_args()
    with redirect_stdout(sys.stderr if args.emit is not None else sys.stdout):
        points=env['profiles'](json.loads(args.points.read_bytes()))
        if args.emit is not None and not 0<=args.emit<len(points):parser.error('position outside the parameter set')
        doc=env['certificate'](points) if not args.check else json.loads(args.check.read_bytes(),object_pairs_hook=env['unique'])
        samples=solve(points,doc,range(len(points)) if args.emit is None else [args.emit])
    if args.emit is not None:sys.stdout.buffer.write(samples[args.emit])
