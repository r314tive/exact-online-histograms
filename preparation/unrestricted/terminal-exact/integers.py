"""Independent finite audit of exact terminal widths using integer state masses.

No imports from the author checkers, LPs, the profile verifier or proof search.
Every term is checked on the actual table, including the seventh stop.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations as choose, combinations_with_replacement as cwr, product, permutations
from functools import cache
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial,prod,lcm,comb
import argparse,sys,copy,json,re
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tables=here.parent/'refute180'/'step186'
source=here.parents[1]/'exact'/'data'/'machine179.json'
A=tuple(range(5));I=A[1:]
Y=list(cwr(A,5));index={y:i for i,y in enumerate(Y)}
V=list(cwr(A,4))
put={(c,v):index[tuple(sorted((*v,c)))] for c in A for v in V}
minus={(c,j):tuple(sorted(x for m,x in enumerate(y) if m!=y.index(c)))for j,y in enumerate(Y)for c in set(y)}
def unique(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
def get(path):
    data=path.read_bytes()
    print(path.name,sha256(data).hexdigest(),flush=True)
    return json.loads(data,object_pairs_hook=unique)
def save(d):return (json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode()
def prob(v):
    assert isinstance(v,str)and re.fullmatch(r'[1-9][0-9]*(?:/[1-9][0-9]*)?',v)
    val=Q(v)
    assert 0<val<=1
    return val
def measure(row,n):
    assert type(row)==dict
    assert all(type(k)==str and k==str(int(k))and 0<=int(k)<n for k in row)
    return {int(k):prob(t) for k,t in row.items()}
def target(n,rows):
    # The old part is selected before seeing c. Keep the argmins as a five-bit mask.
    arg={}
    total=0
    for v in V:
        vals=[rows[c].get(put[c,v],0)for c in A]
        m=min(vals)
        total+=m
        arg[v]=sum(1<<c for c in A if vals[c]==m)
    assert total<=n
    return total,arg
@cache
def oracle(h):
    # Enumerate sets of POSITIONS directly, including repeated letters.
    joint=[Counter(index[tuple(sorted(w))] for w in choose((*h,c),5)) for c in A]
    base=comb(len(h)+1,5)
    assert all(sum(x.values())==base for x in joint)
    skip=joint[0].copy()
    for row in joint[1:]:skip &=row
    read=[r-skip for r in joint]
    prepared,_=target(base,read)
    data={(-1,j):t for j,t in skip.items()}
    for c in A:
        for j,t in read[c].items():
            assert(c,j)in minus
            data[c,j]=t
    return base,data,prepared
def ints(d,w):
    out={j:int(t*w)for j,t in d.items()}
    assert all(x>0 and d[j]*w==x for j,x in out.items())
    return out
def add(left,right,factor=1):
    for j,x in right.items():left[j]=left.get(j,0)+x*factor
def parse(layer,n):
    raw=[];scale=1
    for a in layer:
        assert set(a)==({'skip','read'}|({'next_skip','next_read'}if n else set()))
        out=[]
        for kind,num in ([('',126),('next_',n)] if n else [('',126)]):
            assert type(a[kind+'read'])==list and len(a[kind+'read'])==5
            l=measure(a[kind+'skip'],num)
            r=[measure(w,num) for w in a[kind+'read']]
            assert all(sum(t.values())+sum(l.values())==1 for t in r)
            if not kind:assert all((c,j)in minus for c in A for j in r[c])
            else:assert sum(l.values())==sum(out[0][0].values())
            scale=lcm(scale,*(v.denominator for d in (l,*r)for v in d.values()))
            out.append((l,r))
        raw.append(out)
    laws=[];mins=[]
    for z in raw:
        (sk,rd)=z[0]
        read=[ints(b,scale)for b in rd]
        entry={(c,j):x for c,b in zip((-1,*A),(ints(sk,scale),*read))for j,x in b.items()}
        prior,arg=target(scale,read)
        mins.append(arg)
        trans=[]
        if n:
            sk,rd=z[1]
            for r in rd:
                t=ints(sk,scale)
                add(t,ints(r,scale))
                assert sum(t.values())==scale
                trans.append(t)
        laws.append((entry,prior,trans))
    return scale,laws,mins

def profile6(w,b,p,q):
    # Units of 1/1008. w preserves its last position.
    if len(set(w))==5:
        r,=[i for i in A if w.count(i)==2]
        if r==0:return 68 if b==0 else 12
        if b!=r:return 0
        return 32 if w[-1] in (0,r) else 16
    if len(set(w))==4 and w.count(0)>=2:
        i,=[m for m in I if m not in w]
        t=8+q[i-1] if b==0 else (Q(7,2) if b==i else 4)
        return w.count(0)*(4*p[i-1]+t)
    return 0
def verify(d,p,q,n):
    assert set(d)=={'k','layers'}and type(d['k'])==int and d['k']==5
    assert type(d['layers'])==list and len(d['layers'])==3
    assert all(len(t)==4 and min(t)>=0 and sum(t)==1 for t in (p,q))
    sizes=[126,179,n]
    assert all(type(l)==list and len(l)==s for l,s in zip(d['layers'],sizes))
    z=[parse(layer,nextsize)for layer,nextsize in zip(d['layers'],[179,n,0])]
    reached=[set()for _ in range(3)]
    masses=Counter()
    def visit(h,state,den,t,mult):
        scale,laws,_=z[t]
        assert sum(state.values())==den and min(state.values())>0
        reached[t].update(state)
        fullstep=den*scale
        dec={};paid=0
        for j,m in state.items():
            add(dec,laws[j][0],m)
            paid+=m*laws[j][1]
        div,truth,best=oracle(tuple(sorted(h)))
        assert len(truth)==len(dec) and all(v*div==truth.get(k,0)*fullstep for k,v in dec.items()),(h,t)
        gap=best*fullstep-paid*div
        assert gap>=0
        if t==2:
            expected=profile6(h[:-1],h[-1],p,q)
            assert gap*1008==expected*div*fullstep,(h,gap,div,expected)
            masses[Q(gap,div*fullstep)]+=5*mult
        else:
            assert gap==0
            for c in A:
                nxt={}
                for j,m in state.items():add(nxt,laws[j][2][c],m)
                visit(h+(c,),nxt,fullstep,t+1,mult)
    for j,w in enumerate(Y):
        mult=120//prod(factorial(i)for i in Counter(w).values())
        visit(w,{j:1},1,0,mult)
    assert list(map(len,reached))==sizes
    assert sum(masses.values())==5**8
    assert sum(k*v for k,v in masses.items())==5**8*Q(48,15625)
    assert max(masses)==Q(17,252)
    print('PASS integer joint',n,'mean 48/15625 peak 17/252',sha256(save(d)).hexdigest(),flush=True)
    return z[-1][2]
def unit(i):return tuple(Q(j==i)for j in I)
bar=(Q(1,4),)*4
star=unit(2)
path=(Q(1,2),Q(1,2),Q(0),Q(0))
def interpolate(doc,rows,p,q):
    d=copy.deepcopy(doc)
    for (level,i,c,j),terms in rows.items():
        name=(''if level else 'next_')+('read'if c>=0 else 'skip')
        part=d['layers'][1+level][i][name]
        if c>=0:part=part[c]
        key=str(j)
        w=Q(part.get(key,0))+sum(terms[k]*v for k,v in enumerate((*p,*q)))
        assert 0<=w<=1
        if w:part[key]=str(w)
        else:part.pop(key,None)
    return d
families=('one186','staticStar185','staticPath185','static187')
def load(name,original):
    assert name in families
    main=get(tables/(name+'.json'))
    raw=get(tables/(name+'-axes.json'))
    assert type(raw)==list and raw
    assert save(main['layers'][0])==save(original['layers'][0])
    changed=sum((a['read'],a['skip'])!=(b['read'],b['skip'])
                for a,b in zip(main['layers'][1],original['layers'][1],strict=True))
    n=int(name[-3:])
    assert n in (185,186,187) and changed==48
    dim={}
    for t,i,c,j,*d in raw:
        assert all(type(x)==int for x in (t,i,c,j))
        assert t in (0,1) and 0<=i<(n if t else 179) and -1<=c<5 and 0<=j<(126 if t else n)
        assert all(type(a)in (str,int) for a in d)
        v=tuple(map(Q,d))
        assert len(v)==8 and any(v) and not sum(v[:4]) and not sum(v[4:])
        assert (t,i,c,j) not in dim
        if n==185:assert not any(v[:4])
        dim[t,i,c,j]=v
    destinations={j for l,i,c,j in dim if not l}
    moving={i for l,i,c,j in dim if l}
    assert destinations.isdisjoint(moving)
    assert {(i,c) for l,i,c,j in dim if not l}==({(45,-1)} if name=='one186' else set())
    assert destinations==({129,130,131}if name=='one186'else set())
    assert len(moving)==(8 if n==185 else n-166)
    assert len({i for (l,i,c,j),v in dim.items() if l and any(v[4:])})==8
    assert all(not any(v[4:])for (l,i,c,j),v in dim.items()if not l)
    print('PASS fixed first layer, changed seventh rows',changed,'routes',len({(i,c) for l,i,c,j in dim if not l}),
          'destinations',len(destinations),'moving terminal entries by label',len(moving))
    return main,dim

def check(name,original,extra=True):
    main,dim=load(name,original)
    n=int(name[-3:])
    fixed=(star if 'star' in name.lower() else path)if n==185 else None
    ps=[fixed] if fixed else list(map(unit,I))
    pairs=list(product(ps,map(unit,I)))
    assert interpolate(main,dim,fixed or bar,bar)==main
    mins=[{w:31 for w in V}for _ in range(n)]
    for p,q in pairs:
        d=interpolate(main,dim,p,q)
        masks=verify(d,p,q,n)
        for old,row in zip(mins,masks,strict=True):
            for v,m in row.items():
                old[v]&=m
                assert old[v],(v,m)
    print('PASS common minimizers',len(pairs),'corners',len(mins)*len(V),'label/old-part pairs')
    verify(main,fixed or bar,bar,n)
    if extra:
        p=fixed or tuple(Q(i,10)for i in I)
        q=tuple(Q(5-i,10)for i in I)
        verify(interpolate(main,dim,p,q),p,q,n)
    print('PASS entire family',name,flush=True)
def original():
    assert sha256(source.read_bytes()).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    return get(source)
if __name__=='__main__':
    base=original()
    for name in (sys.argv[1:] or families):check(name,base)
