"""Issue an exact table using the 185 + eta families, or a common 187 table.
Usage: python3 -IBS emit.py --test
       python3 -IBS emit.py --emit 1/2,0,1/2,0 1/4,1/4,1/4,1/4
No solver, local standard-library checks only. The table goes to stdout.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import json,runpy,sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
sec=runpy.run_path(str(here.parents[2]/'constrained'/'section.py'))
def read(path):
    return json.loads(path.read_bytes(),object_pairs_hook=sec['base']['rev']['unique'])
original=read(here.parents[2]/'exact'/'data'/'machine179.json')
Y=sec['Y']
I=(1,2,3,4)
A=(0,*I)
unit=sec['unit']
bary=sec['bary']
short={'staticStar185':unit(2),'staticPath185':(Q(1,2),Q(1,2),Q(0),Q(0))}
@lru_cache(None)
def family(name):
    doc=read(here/(name+'.json'))
    table=read(here/(name+'-axes.json'))
    n=int(name[-3:])
    assert set(doc)=={'k','layers'}and doc['k']==5
    assert list(map(len,doc['layers']))==[126,179,n]
    assert doc['layers'][0]==original['layers'][0]
    ax={}
    for t,i,c,j,*z in table:
        k=t,i,c,j
        assert k not in ax
        sec['where'](doc,k)
        vals=tuple(map(Q,z))
        assert len(vals)==8 and sum(vals[:4])==sum(vals[4:])==0 and any(vals)
        if name in short:assert not any(vals[:4])
        ax[k]=vals
    changes={(i,c)for t,i,c,j in ax if t==0}
    assert changes==({(45,-1)}if name=='one186'else set())
    varying={i for t,i,c,j in ax if t==1}
    qvary={i for (t,i,c,j),z in ax.items()if t==1 and any(z[4:])}
    assert len(varying)==(8 if n==185 else n-166)
    assert len(qvary)==8
    assert not any(any(z[4:])for (t,i,c,j),z in ax.items()if t==0)
    assert not varying&{j for t,i,c,j in ax if t==0}
    return doc,ax,varying
def relabel(v,perm):
    return tuple(sorted(perm[c]for c in v))
@lru_cache(None)
def actions():
    cols=[set()for _ in range(179)]
    for h,z in zip(Y,original['layers'][0],strict=True):
        for c in A:
            mu=Counter()
            for row in [z['next_skip'],z['next_read'][c]]:
                for j,t in row.items():mu[int(j)]+=Q(t)
            assert sum(mu.values())==1
            for j,t in mu.items():cols[j].add((h,c,t))
    back={frozenset(z):j for j,z in enumerate(cols)}
    assert len(back)==179
    out={}
    for order in permutations(I):
        perm=(0,*order)
        pi=[back[frozenset((relabel(h,perm),perm[c],t)for h,c,t in col)]for col in cols]
        assert sorted(pi)==list(range(179))
        out[perm]=pi
    return out
def rename(doc,perm):
    # Middle answers AND transitions depend on the new protocol.
    # Permute both. Leave the first layer unchanged.
    first,middle,last=doc['layers']
    index={str(j):str(Y.index(relabel(h,perm)))for j,h in enumerate(Y)}
    def maprow(row):
        return {index[k]:t for k,t in row.items()}
    def alter(z):
        rr=[None]*5
        for c in A:rr[perm[c]]=maprow(z['read'][c])
        ret={'skip':maprow(z['skip']),'read':rr}
        if 'next_skip'in z:
            nx=[None]*5
            for c in A:nx[perm[c]]=z['next_read'][c]
            ret.update(next_skip=z['next_skip'],next_read=nx)
        return ret
    mid=[None]*179
    for j,k in enumerate(actions()[perm]):mid[k]=alter(middle[j])
    return dict(k=5,layers=[first,mid,[alter(z)for z in last]])
def compute(p,q,static=False):
    for x in [p,q]:assert len(x)==4 and min(x)>=0 and sum(x)==1
    tag='static187'if static else 'one186'
    perm=A
    if not static:
        for name,base in short.items():
            who=next((v for v in actions()if tuple(p[v[i]-1]for i in I)==base),None)
            if who is not None:tag=name;perm=who;break
    doc,ax,_=family(tag)
    p0,q0=[tuple(x[perm[i]-1]for i in I)for x in (p,q)]
    d=sec['lift'](doc,ax,p0,q0)
    if perm!=A:d=rename(d,perm)
    raw=sec['normalize'](d)
    sec['verify'](raw,p,q,int(tag[-3:]))
    return raw
def test():
    print('PASS permutations',len(actions()))
    q=sec['vector']('1/21,2/21,7/21,11/21')
    for count in (1,2):
        for at in combinations(I,count):
            p=tuple(Q(1 if i in at else 0,count)for i in I)
            doc=json.loads(compute(p,q))
            assert len(doc['layers'][2])==185
    p=sec['vector']('1/9,0,1/3,5/9')
    assert len(json.loads(compute(p,q))['layers'][2])==186
    assert len(json.loads(compute(p,q,True))['layers'][2])==187
    print('PASS all ten special p with asymmetric q, nonspecial p, fixed-transition variant')
if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--test',action='store_true')
    mode.add_argument('--emit',nargs=2,type=sec['vector'],metavar=('P','Q'))
    parser.add_argument('--static',action='store_true',help='use one common transition table on the full product')
    args=parser.parse_args()
    if args.test:test()
    else:
        with redirect_stdout(sys.stderr):data=compute(*args.emit,args.static)
        sys.stdout.buffer.write(data)
