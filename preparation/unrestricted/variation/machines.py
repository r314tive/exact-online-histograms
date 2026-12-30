"""Construct one common transition table and optimal conditional responses."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from contextlib import redirect_stdout
from itertools import product
import sys,json,runpy,argparse
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
env=runpy.run_path(str(home/'envelope.py'))
I=env['I']
with redirect_stdout(sys.stderr):
    model=runpy.run_path(str(home.parent/'first-attack/lower-width/one.py'))
    encoder=runpy.run_path(str(home.parent/'addenda/prices.py'))['serialize']
    published=runpy.run_path(str(home.parent/'test_family.py'))['section']
(A,V,U,split,combine,mass,transposition,k,machine,construct,valid,bare,sx,shift)=(
    model[j] for j in ('A V U split combine mass transposition k machine construct valid bare sx shift').split())

def constants(given):
    """The common half-unit from a scaled certificate, in original coordinates."""
    doc=given['p']
    G=env['parse_name'](doc['group'])
    frozen=env['parse_name'](doc['fixed'])
    chosen=set(G)-set(frozen)
    symmetric=chosen==set(I)
    pivot=1 if symmetric else min(set(I)-chosen)
    perm=transposition(pivot)
    # The first six entries for each required index are the two
    # non-root targets at the three roots different from that index.
    it=iter(map(Q,doc['solution']))
    H={}
    for i in G:
        row=Counter({(perm[i],U[perm[i]]):Q(1,2)})
        for c in env['rest'](i):
            w={j:next(it) for j in env['rest'](i,c)}
            w[c]=(4 if i in frozen else 1)-sum(w.values())
            assert min(w.values())>=0
            if i not in chosen:continue
            for j,t in w.items():
                if t:row[perm[c],V(perm[i],perm[j])]=t/2
        if i not in chosen:continue
        if symmetric:
            row[0,U[perm[i]]]=Q(1,2)
        else:
            assert perm[i]!=1
            row.update({(0,v):t for (c,v),t in row.items() if c==1})
        assert mass(row)==Q(1,2)
        H[perm[i]]=row
    return H,symmetric,perm

def make(y,q,H,symmetric,perm):
    flows=Counter({(perm[i],perm[j],perm[c]):x for (i,c,j),x in y.items() if x})
    labs,T=construct(flows,1,H) if symmetric else machine(flows,False,1,H)
    # The eight q-only laws remain separate and may be filled directly at q.
    for i in I:
        for index in (k(i)+1,k(i)+2):
            assert labs[index]==split(index,0,1)
            labs[index]=combine(*((q[j-1],split(index,0,perm[j])) for j in I))
    valid(labs,T)
    if perm!=A:
        labs={s:sx(r,perm) for s,r in labs.items()}
        T={shift(branch,perm):row for branch,row in T.items()}
        valid(labs,T)
    assert len(labs)==191+len(H)+int(symmetric)
    return labs,T

def encode(labs,T):
    # The branch coefficient convention of upper.py uses a factor of 56.
    transitions={ab:{j:t/56 for j,t in row.items()} for ab,row in T.items()}
    terms={s:{(c,''.join(map(str,v))):w for (c,v),w in r.items()} for s,r in labs.items()}
    return encoder(transitions,terms)

def audit(points,document,indices):
    value,family=env['check'](points,document)
    H,symmetric,perm=constants(document)
    changes=set()
    samples={}
    T0=None
    for pos,((p,q),(_,y)) in enumerate(zip(points,family,strict=True)):
        labs,T=make(y,q,H,symmetric,perm)
        signature={j:bare(row) for j,row in labs.items()}
        if T0 is None:T0=T;ref=signature
        assert T0==T and set(ref)==set(signature)
        changes.update(j for j in labs if ref[j]!=signature[j])
        if pos in indices:
            v=encode(labs,T)
            published['verify'](v,p,q,len(labs))
            samples[pos]=v
    assert len(changes)==value and set(indices)==set(samples)
    print('PASS common transitions, conditional response price',value,'width',len(labs),
          'shared',len(H),'indices',sorted(changes),'points',len(points),'decoded',len(samples),flush=True)
    return samples

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=Path,help='nonempty JSON array of [p,q] pairs')
    parser.add_argument('--check',type=Path,help='use a checked price certificate instead of solving')
    parser.add_argument('--emit',type=int,help='output the machine at this zero-based position')
    a=parser.parse_args()
    with redirect_stdout(sys.stderr if a.emit is not None else sys.stdout):
        points=env['profiles'](json.loads(a.points.read_bytes()))
        if a.emit is not None and not 0<=a.emit<len(points):parser.error('position outside the parameter set')
        doc=env['certificate'](points) if not a.check else json.loads(a.check.read_bytes(),object_pairs_hook=env['unique'])
        samples=audit(points,doc,range(len(points)) if a.emit is None else [a.emit])
    if a.emit is not None:sys.stdout.buffer.write(samples[a.emit])

if __name__=='__main__':main()
