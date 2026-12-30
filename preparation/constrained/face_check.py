"""Affine hull of the mean-optimal profiles with the published six-letter law.

A strengthening of the mean certificate exposes enough forced-zero entries.
All row-space calculations below use the original, unquotiented equations.
The lower dimension uses only the positive entries of a feasible witness.
No solver, floating-point optimization, or numerical rank tolerance is used.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json,sys,runpy

if not __debug__:raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
sy=runpy.run_path(str(here/'symmetric.py'))
wide=runpy.run_path(str(here/'wide.py'))
Basis=runpy.run_path(str(here/'echelon.py'))['Basis']
def exposed(check_closure=True):
    lib,doc,lp,peak,go,offset,costs=sy['read']('bare')
    q,j,obj,cv=sy['quotient'](doc,lib['env'],lp,peak,go,validate=check_closure)
    raw=json.loads((here/'mean-face.json').read_bytes(),object_pairs_hook=wide['unique'])
    mult={int(k):Q(v) for k,v in raw.items()}
    assert len(raw)==len(mult)==1360 and all(0<=k<len(q.rows) for k in mult)
    coef=Counter(obj)
    val=Q(0)
    for k,v in mult.items():
        lo,hi=q.bounds[k]
        edge=lo if v>0 else hi
        assert type(edge) in (int,Q)
        val+=edge*v
        for i,x in q.rows[k].items():
            assert type(x) in (int,Q)
            coef[i]-=x*v
    zeros={k for k,x in coef.items() if x}
    assert min(coef.values())>=0 and val==-15443610 and len(zeros)==1688
    assert (offset+val)/(336*5**7)==Q(48,15625)
    allow={i for i,k in enumerate(cv) if k not in zeros}
    assert len(allow)==10859
    print('PASS dual, exposed zeros',len(zeros),'orbits and',len(cv)-len(allow),'original variables')
    return lp,costs,allow
def positive(lp):
    lib,doc,f,peak,go,offset,costs=sy['read']('fixed')
    q,j,obj,cv=sy['quotient'](doc,lib['env'],f,peak,go)
    val=wide['sparse']('primal',len(q.var))
    sol=[val.get(k,Q()) for k in cv]
    assert len(sol)==len(f.var)==38856 and min(sol)>=0
    assert all(lo<=sum(sol[k]*x for k,x in row.items())<=hi
               for row,(lo,hi) in zip(f.rows,f.bounds,strict=True))
    assert sol[peak]==Q(68,3) and sum(sol[k]*v for k,v in go.items())==-15443610
    keep={v:sol[k] for k,v in enumerate(f.var) if sol[k] and v!=('cost',)}
    pos={i:keep[x] for i,x in enumerate(lp.var) if x in keep}
    assert len(keep)==len(pos)==8554
    return pos

def linear(lp,costs,allow,upper=True):
    def short(row):return {k:x for k,x in row.items() if k in allow}
    rows=[short(r) for r,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u]
    basis=Basis()
    before=basis.fill(rows)
    # For every class that can vary, take unit scale at three copies
    # of symbol 0, and 2/3 at two copies. Split b=0 from the other b.
    canonical={}
    relevant=[]
    weights=Counter()
    for (w,b),(best,p,n) in costs.items():
        v=short(p)
        if len(set(w))==4 and w.count(0)>=2:
            i=next(g for g in range(1,5) if g not in w)
            label=i,int(b!=0)
            v={k:Q(3*x,w.count(0)) for k,x in v.items()}
            if label not in canonical:canonical[label]=v
            d=Counter(v)
            d.subtract(canonical[label])
            assert not basis.reduce(d)
            relevant.append(v)
            weights[label]+=n*w.count(0)
        else:
            assert not basis.reduce(v)
    for j in [0,1]:
        a=Counter()
        for i in range(1,5):a.update(canonical[i,j])
        assert not basis.reduce(a)
        assert len({weights[i,j] for i in range(1,5)})==1
    assert len(relevant)==80 and len(canonical)==8
    # Rank increases by six on adjoining the cost rows. At the second
    # pass these are two-sided directions since all allowed variables
    # are strictly positive in a genuine fixed-middle solution.
    after=basis.fill(list(canonical.values()))
    assert after-before==6
    print('PASS',('necessary' if upper else 'attainable'),'linear dimension',after-before,
          'variables',len(allow),'rank before and after',before,after,
          'varying input classes',len(relevant),'of',len(costs))
    return before
def run():
    lp,costs,allow=exposed()
    assert linear(lp,costs,allow)==9024
    pos=positive(lp)
    assert pos.keys()<=allow
    linear(lp,costs,pos,False)
    print('PASS affine hull, two zero-sum four-vectors, common factor 2/3')
if __name__=='__main__':run()
