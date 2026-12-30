"""Exact examples with S in {1,4,5,...,21} on a single 188-label transition table."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from collections import Counter
import copy, sys, os, gzip, json
if not __debug__:raise SystemExit('use python3 -IBS')
anchor=Path(__file__).with_name('spectrum188.json.gz')
data=anchor.read_bytes()
assert sha256(data).hexdigest()=='05eb80ef0a9fb471426935af830ced0c0a022d90984fed901521a0849695249c'
def unique(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
doc,raw=json.loads(gzip.decompress(data),object_pairs_hook=unique)
axes={(l,c,y):tuple(map(Q,vec)) for l,c,y,*vec in raw}
assert len(axes)==len(raw) and all(len(v)==6 for v in axes.values())
Y=list(combinations_with_replacement(range(5),5))
def index(v):return Y.index(tuple(sorted(v)))
def edge(i,j):return (0,0,*sorted({1,2,3,4}-{i,j}))
def T(i):return (0,0,0,i)
def shift(i):return 5*(i-1)
def G(i):return {166+shift(i):Q(-1,24),169+shift(i):Q(1,45),170+shift(i):(Q(3,10) if i==1 else Q(1,5))}
def H(i):return G(i) if i!=1 else {166:Q(-1,24),168:Q(-1,45),186:Q(1,2)}
def K(i):return {167+shift(i):(Q(6,193)if i==1 else Q(2,65)),168+shift(i):Q(-1,45)}
eps=Q(1,1000)
def build(s):
    # First coordinate is the number of shared p labels, including 168.
    # Second coordinate is the number of additional shared q labels.
    if isinstance(s,tuple):
        a,b=s
        if a not in (1,9,10,11,12,13,14)or b not in (0,3,4,5,6,7):raise ValueError(s)
    elif s==1: a,b=1,0
    elif s==4:a,b=1,3
    elif 5<=s<=8:a,b=1,s-1
    elif 9<=s<=14:a,b=s,0
    elif 15<=s<=18:a,b=s-4,4
    elif 19<=s<=21:a,b=14,s-14
    else:raise ValueError(s)
    raw=Counter()
    def change(vec,i,j,v,steps):
        for t,sign in ((i,1),(j,-1)):
            for l,x in vec(t).items():
                for c in steps:raw[l,c,index(v if c==-1 else (*v,c))]+=sign*x
    def cycle(vec,seq,c=None):
        for i,j in zip(seq,seq[1:]+seq[:1],strict=True):
            change(vec,i,j,edge(i,j),range(5) if c is None else [c])
    if a==9:cycle(H,[1,2,3])
    if a==10:cycle(G,[1,3,4],2)
    if a==11:
        cycle(H,[1,2,3])
        cycle(G,[1,2,3],4)
    if a==12:cycle(H,[1,2,3,4])
    if a==13:
        cycle(G,[1,3,4],2)
        cycle(G,[1,2,4],3)
    if a==14:
        cycle(H,[1,2,3])
        cycle(G,[1,3,4],2)
    if b==3:
        change(K,1,2,T(3),[0])
        change(K,2,1,T(4),[0])
    if b in (4,6):
        for j in ([3]if b==4 else[3,4]):
            change(K,2,j,T(1),range(5))
            change(K,j,2,T(7-j),range(5))
    if b in (5,7):
        for j in ([2] if b==5 else [2,3]):
            change(K,4,1,(0,0,0,2,3),[-1])
            change(K,j,4,T(1),range(5))
            change(K,1,j,T(4),range(5))
    return {k:x for k,x in raw.items()if x}
def example(s,p,q):
    p,q=tuple(map(Q,p)),tuple(map(Q,q))
    assert len(p)==len(q)==4 and min(p+q)>=0 and sum(p)==sum(q)==1
    gain=eps*min(p)*q[0]
    out=copy.deepcopy(doc)
    for (l,c,y),x in axes.items():
        row=out['layers'][2][l]
        a=row['skip'] if c==-1 else row['read'][c]
        v=Q(a.get(str(y),0))+sum(t*w for t,w in zip(x,p[1:]+q[1:],strict=True))
        assert v>=0
        if v:a[str(y)]=str(v)
        else:a.pop(str(y),None)
    for (l,c,y),x in build(s).items():
        row=out['layers'][2][l]
        a=row['skip'] if c==-1 else row['read'][c]
        v=Q(a.get(str(y),0))+gain*x
        assert v>=0,(l,c,y,v)
        if v:a[str(y)]=str(v)
        else:a.pop(str(y),None)
    return out
if __name__=='__main__':
    s,p,q=sys.argv[1:]
    s=tuple(map(int,s.split(','))) if ',' in s else int(s)
    print(json.dumps(example(s,p.split(','),q.split(',')),sort_keys=True,separators=(',',':')))
