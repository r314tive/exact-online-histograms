"""Optimal example at d=16/3 where all 21 variable labels depend on p and q.
Run with two comma-separated rational simplex vectors to emit one exact JSON machine.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from collections import Counter
import copy, sys, os, gzip, json
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[2]
anchor=U/'stop-seven/split-16-3.json.gz'
data=anchor.read_bytes()
assert sha256(data).hexdigest()=='de2ee37364102e7eb47aba9e648e2eeeff79fc9a08133b19ad2f0ddb75afe6d9'
def unique(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
doc,raw=json.loads(gzip.decompress(data),object_pairs_hook=unique)
axes={(l,c,y):tuple(map(Q,vec)) for layer,l,c,y,*vec in raw if layer==1}
assert len(axes)==len(raw) and all(len(v)==8 for v in axes.values())
Y=list(combinations_with_replacement(range(5),5))
def index(v):return Y.index(tuple(sorted(v)))
def edge(i,j):return (0,0,*sorted({1,2,3,4}-{i,j}))
def T(i):return (0,0,0,i)
def shift(i):return 5*(i-1)
def G(i):return {166+shift(i):Q(-1,24),169+shift(i):Q(1,45),170+shift(i):(Q(3,10) if i==1 else Q(1,5))}
def H(i):return G(i) if i!=1 else {166:Q(-1,24),168:Q(-1,45),186:Q(1,2)}
def K(i):return {167+shift(i):(Q(6,193)if i==1 else Q(2,65)),168+shift(i):Q(-1,45)}
def build_delta(all_slices=False):
    raw=Counter()
    def change(vec,i,j,v,kind,rate=Q(1)):
        for t,sign in ((i,1),(j,-1)):
            for l,x in vec(t).items():
                a=rate*sign*x
                if kind=='skip':raw[l,-1,index(v)]+=a
                else:
                    for c in (range(5) if kind=='prep' else [2]):
                        raw[l,c,index((*v,c))]+=a
    # One cycle of prepared parts, one of residuals at input 2.
    for i,j in [(1,2),(2,3),(3,1)]:change(H,i,j,edge(i,j),'prep')
    for i,j in [(1,3),(3,4),(4,1)]:change(G,i,j,edge(i,j),'residual')
    # Two cycles mixing skips and preparations on the eight T suppliers.
    for j in (() if all_slices else (2,3)):
        change(K,4,1,(0,0,0,2,3),'skip')
        change(K,j,4,T(1),'prep')
        change(K,1,j,T(4),'prep')
    return {k:x for k,x in raw.items() if x}
delta=build_delta()
eps=Q(1,1000)
def emit(p,q,all_slices=False,cut=Q(0)):
    delta=build_delta(all_slices)
    p=tuple(map(Q,p))
    q=tuple(map(Q,q))
    assert len(p)==len(q)==4 and min(p+q)>=0 and sum(p)==sum(q)==1
    cut=Q(cut)
    assert 0<=cut<=1
    z=eps*min(p)*max(Q(0),q[0]-cut)
    obj=copy.deepcopy(doc)
    for k in sorted(axes.keys()|delta.keys()):
        l,c,y=k
        row=obj['layers'][2][l]
        out=row['skip'] if c==-1 else row['read'][c]
        u=Q(out.get(str(y),0))+z*delta.get(k,0)+sum(x*b for x,b in zip(axes.get(k,()),p+q))
        assert u>=0,(k,u,p,q)
        if u:out[str(y)]=str(u)
        else:out.pop(str(y),None)
    return obj
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('p')
    ap.add_argument('q')
    ap.add_argument('--all-slices',action='store_true')
    ap.add_argument('--cut',type=Q,default=Q(0))
    args=ap.parse_args()
    obj=emit(args.p.split(','),args.q.split(','),args.all_slices,args.cut)
    print(json.dumps(obj,sort_keys=True,separators=(',',':')))
