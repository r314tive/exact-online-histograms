"""Audit an affine rational witness with a variable stop-seven decoder.
Only uses the raw input table, the fixed reference and both word checkers.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product, combinations
from collections import Counter
import gzip,json,platform,sys,runpy
if not __debug__:raise SystemExit('enable assertions')
U=Path(__file__).resolve().parents[1]
sec=runpy.run_path(str(U.parent/'constrained'/'section.py'))

def read(path):
    payload=path.read_bytes()
    print('input',path.name,len(payload),sha256(payload).hexdigest())
    if path.name.endswith('.gz'):payload=gzip.decompress(payload)
    return json.loads(payload,object_pairs_hook=sec['base']['rev']['unique'])

from math import prod,factorial
from math import comb,lcm
def profile(doc,peaks,cumulative,rep):
    old,a,b=doc['layers']
    Y=sec['Y']
    idx=[[str(Y.index(tuple(sorted((*v,c))))) for c in range(5)] for v in sec['V']]
    def prepared(x):
        rows=[{k:Q(u)for k,u in row.items()}for row in x['read']]
        return sum((min(rows[c].get(k[c],Q())for c in range(5))for k in idx),Q())
    def t(x,c):
        weights=Counter({int(k):Q(v) for k,v in x['next_skip'].items()})
        weights.update({int(k):Q(v) for k,v in x['next_read'][c].items()})
        assert sum(weights.values())==1
        return weights
    def best(w):
        sums=[w.count(i)for i in range(5)]
        l=min(prod(n for i,n in enumerate(sums)if i!=j)for j in range(5))
        return Q(comb(len(w),4)-5*l,comb(len(w)+1,5))
    p7,p8=[list(map(prepared,s))for s in (a,b)]
    for h,v in zip(old,Y,strict=True):assert prepared(h)==best(v)
    back=[[sum((pr*p8[i]for i,pr in t(row,c).items()),Q())for c in range(5)]for row in a]
    earlier,last={},{}
    for row,hist in zip(old,Y,strict=True):
        for c in range(5):
            mu=t(row,c)
            prefix=hist+(c,)
            earlier[hist,c]=best(prefix)-sum(pr*p7[i]for i,pr in mu.items())
            for s in range(5):
                last[hist,c,s]=best(prefix+(s,))-sum(pr*back[i][s]for i,pr in mu.items())
    assert len(earlier)==630 and len(last)==3150
    assert max(earlier.values())==peaks[1] and max(last.values())==peaks[2]
    assert max(earlier[h,c]+cost for (h,c,b),cost in last.items())==cumulative
    for q,r in zip([earlier,last],rep['deficit_histograms'][1:],strict=True):
        assert min(q.values())>=0 and Counter(q.values())=={Q(k):n for k,n in r.items()}
    if not peaks[1]:
        assert last==sec['tables']['table'](doc)
    return last

def validate(raw,p,q,width):
    forward,backward=sec['base']['fwd'],sec['base']['rev']
    doc=forward['decode'](raw.decode())
    shape,peaks,cumulative,n=forward['validate'](doc)
    assert shape==(126,179,width) and n==15750
    assert peaks[0]==0 and peaks[2]==Q(17,252)
    rep=backward['verify'](doc)
    assert rep['reached']==list(shape) and rep['terminal']==n and rep['stops']==19530
    assert tuple(max(map(Q,r.keys()))for r in rep['deficit_histograms'])==peaks
    assert Q(rep['worst_sum'])==cumulative
    fees=profile(doc,peaks,cumulative,rep)
    assert len(fees)==3150
    total=0
    for (h,a,b),fee in fees.items():
        w=h+(a,)
        if len(set(w))==4 and w.count(0)>=2:
            i=next(i for i in range(1,5)if i not in w)
            price=Q(w.count(0),3)*(4*p[i-1]+(8+q[i-1] if b==0 else Q(7,2) if b==i else 4))
        else:
            price=sec['tables']['center'](w,b)
        assert price==336*fee
        total+=fee*(600//prod(factorial(h.count(i))for i in range(5)))
    assert total/5**8==Q(48,15625)
    print('PASS final',width,'peaks',*peaks,'cumulative',cumulative,sha256(raw).hexdigest())
    return peaks[1],cumulative,rep['deficit_histograms'][1]

def replace(data):
    doc,rows=data
    assert list(map(len,doc['layers']))==[126,179,189]
    original=read(U.parent/'exact'/'data'/'machine179.json')
    ref=read(U/'refute180'/'step186'/'static187.json')
    assert doc['layers'][0]==original['layers'][0]==ref['layers'][0]
    for name,b in [('original',original),('static',ref)]:
        def key(x):return x['skip'],x['read']
        changes=[i for i,(l,r) in enumerate(zip(doc['layers'][1],b['layers'][1],strict=True)) if key(l)!=key(r)]
        mass=[i for i in changes if sum(map(Q,doc['layers'][1][i]['skip'].values()))!=sum(map(Q,b['layers'][1][i]['skip'].values()))]
        print('CHANGES',name,len(changes),len(mass),changes)
    axes={}
    for t,i,c,j,*v in rows:
        k=t,i,c,j
        assert t==1 and k not in axes and len(v)==8
        sec['where'](doc,k)
        w=tuple(map(Q,v))
        assert not sum(w[:4]) and not sum(w[4:])
        axes[k]=w
    return doc,axes

def laws(row):
    return [Counter({k:Q(v) for k,v in row['skip'].items()})+Counter({k:Q(v) for k,v in rc.items()}) for rc in row['read']]
def distance(l,r):
    return max(sum((a-b).values()) for a,b in zip(l,r,strict=True))
def check(data,z):
    d=z
    gap=8*(4*z+5*d)-837
    eps=2*d/z-2
    print('D d eps margin',z,d,eps,gap,flush=True)
    assert Q(13)<=z<=Q(161,12)
    z=2*(d+12)/5
    doc,axes=replace(data)
    ds={}
    reports=[]
    def point(p,q):
        obj=sec['lift'](doc,axes,p,q)
        assert obj['layers'][:2]==doc['layers'][:2]
        raw=sec['normalize'](obj)
        reports.append(validate(raw,p,q,189))
        return obj
    for i,j in sec['grid']:ds[i,j]=point(sec['unit'](i),sec['unit'](j))
    sec['common'](list(ds.values()),range(189))
    def row(i,j,k):return ds[i,j]['layers'][2][k]
    P,Qa={},{}
    for k in range(189):
        if all(row(i,j,k)==row(1,1,k) for i,j in ds):continue
        L={(i,j):laws(row(i,j,k))for i,j in ds}
        a=max(distance(L[i,x],L[j,x])for i,j in combinations(range(1,5),2)for x in range(1,5))
        b=max(distance(L[x,i],L[x,j])for i,j in combinations(range(1,5),2)for x in range(1,5))
        if a:P[k]=a
        if b:Qa[k]=b
    assert len(P)==14 and len(Qa)==8 and set(P).intersection(Qa)=={173}
    assert max(P.values())==2/z and max(Qa.values())==3/(150-4*d)
    assert max(max(distance(laws(row(i,j,k)),laws(row(u,v,k))) for (i,j),(u,v) in combinations(ds,2)) for k in P.keys()|Qa.keys())==2/z
    print('OUTPUT',[(k,str(x)) for k,x in P.items()],[(k,str(x)) for k,x in Qa.items()])
    for p,q in [(sec['bary'],sec['bary']),((Q(),Q(2,17),Q(4,17),Q(11,17)),(Q(1,13),Q(1,13),Q(6,13),Q(5,13))),
                ((Q(1,7),Q(1,7),Q(5,7),Q()),(Q(3,8),Q(),Q(),Q(5,8)))]:
        point(p,q)
    assert all(r[0]==reports[0][0] and r[2]==reports[0][2]for r in reports)
    assert reports[0][:2]==(0,Q(17,252))
    print('PROFILE 7',reports[0][2],'worst cumulative sampled',max(r[1] for r in reports))
    print('PASS 3150 representatives 16 corners, 3 more profiles, common minima, P14 Q8 union21, Lp Lq',2/z,3/(150-4*d))

if __name__=='__main__':
    print(platform.platform(),sys.version)
    path,z=sys.argv[1:] or ('beta19/end.json.gz','161/12')
    if path=='family':
        data=runpy.run_path(str(U/'beta19/family.py'))['build'](2*(Q(z)+12)/5)
    else:data=read(U/path)
    check(data,Q(z))
