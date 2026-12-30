"""Inspect or instantiate affine tables in the common-transition papers.

--emit NAME P Q writes a checked standalone JSON. The inspector compares
observed laws after summing skip and read for every last symbol.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse, sys, json, runpy
from collections import Counter
from itertools import product, permutations
from contextlib import redirect_stdout
if not __debug__:raise SystemExit('enable assertions')
U=Path(__file__).resolve().parents[1]
sec=runpy.run_path(str(U.parent/'constrained'/'section.py'))
catalog={
# key: base file, axis file, width, p changes, total changes, q slope
 'static187':('refute180/step186/static187',None,187,21,21,None),
 'smooth14':('slicebuild/smooth14-187','slicebuild/smooth14',187,14,21,'3/118'),
 'smooth18':('slicebuild/smooth18-187','slicebuild/smooth18',187,18,21,'1/50'),
 'short187':('qslope/short-187','qslope/short',187,14,21,'3/122'),
 'middle188':('qslope/middle-188','qslope/middle',188,14,21,'3/130'),
 'middle189':('qslope/middle-189','qslope/middle',189,14,21,'3/130'),
 'pure188':('slicelower/pure188',None,188,14,22,'1/44'),
 'pure189':('slicelower/pure189',None,189,14,22,'3/134'),
 'wide190':('qslope/wide-190','qslope/wide',190,12,20,'3/130'),
 'uniform190':('search186/uniform190',None,190,12,20,None),
 'separated190':('search186/separated190',None,190,12,20,None),
}
def load(path):
    return json.loads((U/(path+'.json')).read_bytes(),object_pairs_hook=sec['base']['rev']['unique'])
original=load('../exact/data/machine179')
def read(name):
    f,a,n,*_=catalog[name]
    d=load(f)
    assert list(map(len,d['layers']))==[126,179,n] and d['layers'][0]==original['layers'][0]
    axes={}
    for t,i,c,j,*r in load((a or f)+'-axes'):
        key=t,i,c,j
        assert t==1 and key not in axes and len(r)==8
        sec['where'](d,key)
        g=tuple(map(Q,r))
        assert not sum(g[:4]) and not sum(g[4:]) and any(g)
        axes[key]=g
    return d,axes
def emit(name,p,q):
    data,axes=read(name)
    final=sec['lift'](data,axes,p,q)
    assert final['layers'][:2]==data['layers'][:2]
    raw=sec['normalize'](final)
    sec['verify'](raw,p,q,catalog[name][2])
    return raw

def inspect(name):
    d,axes=read(name)
    _,_,n,r,k,m=catalog[name]
    # Contributions to a histogram may be made by both reading and skipping.
    laws={}
    changed=[set(),set()]
    for (t,i,c,j),x in axes.items():
        for b in (range(5) if c==-1 else (c,)):
            rec=laws.setdefault((i,b),{}).setdefault(j,[Q()]*8)
            for a,w in enumerate(x):rec[a]+=w
    joint=Q()
    slopes=[Q(),Q()]
    pairs=list(permutations(range(4),2))
    for (i,c),responses in laws.items():
        assert all(not sum(r[j]for r in responses.values())for j in range(8))
        # Integer arithmetic after finding a common local denominator.
        from math import lcm
        den=lcm(*(x.denominator for r in responses.values()for x in r))
        def delta(off,a,b):
            return tuple(int(den*(r[a+off]-r[b+off]))for r in responses.values())
        moves=[]
        for z in range(2):
            s=[delta(4*z,a,b) for a,b in pairs]
            moves.append(s)
            local=Q(max(sum(map(abs,diff))for diff in s),2*den)
            slopes[z]=max(slopes[z],local)
            if local:changed[z].add(i)
        joint=max(joint,Q(max(sum(abs(x+y)for x,y in zip(u,v,strict=True))
                                for u,v in product(*moves)),2*den))
    assert max(slopes)<=joint<=sum(slopes)
    assert list(map(len,changed))==[r,8] and len(set.union(*changed))==k
    if m is not None:assert slopes[1]==Q(m)
    print('PASS trade',name,n,r,8,k,*slopes,joint)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',nargs=3,metavar=('TABLE','P','Q'))
    a=parser.parse_args()
    if a.emit:
        name,p,q=a.emit
        if name not in catalog:parser.error('choose from '+', '.join(catalog))
        try:p,q=map(sec['vector'],(p,q))
        except argparse.ArgumentTypeError as e:parser.error(str(e))
        with redirect_stdout(sys.stderr):raw=emit(name,p,q)
        sys.stdout.buffer.write(raw)
    else:
        print('Table width p-count q-count union L_p L_q L')
        for name in catalog:inspect(name)
if __name__=='__main__':main()
