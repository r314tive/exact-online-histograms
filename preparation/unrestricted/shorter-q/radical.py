"""Direct exact recheck of one emitted machine at a given profile.

Handles rationals and a+b*sqrt(M), written a~b (M=65521 by default). The verifier uses
integer pairs with a common denominator and computes its own stopping
laws from the uniform-subset definition, without the affine checker.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement as bags
from math import comb, factorial, prod, lcm, isqrt
from hashlib import sha256
import copy, json, os, re, runpy, sys

if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
family=runpy.run_path(str(here.parent/'read-wide8'/'family.py'))
H,num=family['H'],family['num']
Bstar=3/(150-4*H)
M=65521
assert (255**2<M<256**2 and 22*H*H-161*H==450 and Bstar>F(9,338))
A=tuple(range(5))
Y=list(bags(A,5))
V=list(bags(A,4))
at={y:i for i,y in enumerate(Y)}
index={v:tuple(at[tuple(sorted(v+(i,)))]for i in A) for v in V}
zero=(0,0)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def times(x,y,M=M):return x[0]*y[0]+M*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def neg(x):return -x[0],-x[1]
def mul(x,a):return x[0]*a,x[1]*a
def positive(x,M=M):
    a,b=x
    if not b:return a>0
    if a>=0 and b>=0:return True
    if a<=0 and b<=0:return False
    return (a>0)==(a*a>M*b*b)
def least(xs,M=M):
    it=iter(xs)
    v=next(it)
    for t in it:
        if positive(plus(v,neg(t)),M):v=t
    return v

def strict(pairs):
    out=dict(pairs)
    assert len(out)==len(pairs)
    return out
@lru_cache(maxsize=1)
def standard():
    raw=(here.parents[1]/'exact/data/machine179.json').read_bytes()
    return json.loads(raw,object_pairs_hook=strict)['layers'][0]
@lru_cache(maxsize=1024)
def target(z):
    # Histograms of all choices of five positions, including any
    # collisions of equal letters. A skip must be common to all inputs.
    den=comb(len(z)+1,5)
    obs=[Counter(at[tuple(sorted(y))]for y in choose(z+(c,),5))for c in A]
    ks=set().union(*(row.keys()for row in obs))
    joint={}
    for j in ks:
        s=min(row[j] for row in obs)
        if s:joint[-1,j]=s
        for c,row in enumerate(obs):
            if row[j]>s:joint[c,j]=row[j]-s
    cap=sum(min(joint.get((c,ids[c]),0)for c in A) for ids in index.values())
    assert all(sum(x for (c,j),x in joint.items() if c in (-1,b))==den for b in A)
    return joint,den,cap

def parts(raw):
    assert isinstance(raw,str)
    x=raw.split('~')
    assert len(x) in (1,2)
    assert all(re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?',s) for s in x)
    a=F(x[0])
    b=F(x[1])if len(x)==2 else F()
    assert str(a)+('~'+str(b) if b else '')==raw
    return a,b

def mix(freq,rows,M=M):
    out={}
    for i,x in freq.items():
        for k,y in rows[i].items():
            out[k]=plus(out.get(k,zero),times(x,y,M))
    return out
def decode(row,links,unit,number,M=M):
    yes=bool(links)
    assert set(row)==({'skip','read'}|({'next_skip','next_read'}if yes else set()))
    assert type(row['read']) is list and len(row['read'])==5
    if yes:assert type(row['next_read'])is list and len(row['next_read'])==5
    response={}
    flow=[]
    for c in (-1,)+A:
        src=row['skip']if c<0 else row['read'][c]
        total=zero
        assert type(src)is dict
        for key,v in src.items():
            j=int(key)
            assert str(j)==key and 0<=j<126 and (c<0 or c in Y[j])
            value=number[v]
            assert positive(value,M)
            response[c,j]=value
            total=plus(total,value)
        if c<0:skip=total
        else:assert plus(skip,total)==unit
        if not yes:continue
        targets=row['next_skip']if c<0 else row['next_read'][c]
        assert type(targets)is dict
        st=zero
        curr={}
        for key,v in targets.items():
            i=int(key)
            assert str(i)==key and 0<=i<links
            value=number[v]
            assert positive(value,M)
            curr[i]=value
            st=plus(st,value)
        assert st==total
        if c<0:idle=curr
        else:
            for i,v in idle.items():curr[i]=plus(v,curr.get(i,zero))
            flow.append(curr)
    if yes:return response,flow
    prepared=zero
    for ids in index.values():
        prepared=plus(prepared,least((response.get((c,ids[c]),zero)for c in A),M))
    return response,{0:prepared}

def scaled(w,t,b,p,q):
    # Scaled deficit 336*delta, with original last symbol kept separate.
    if len(set(w))==5:
        r=next(i for i in A if w.count(i)==2)
        if r==0:return F(68,3)if b==0 else F(4)
        return F(0) if b!=r else F(32 if t in (0,r)else 16,3)
    if len(set(w))==4 and w.count(0)>=2:
        i=next(i for i in A if i not in w)
        return F(w.count(0),3)*(4*p[i-1]+(8+q[i-1] if b==0 else F(7,2) if b==i else 4))
    return F()

def verify(raw,p,q,width=188,radicand=M):
    m=radicand
    assert type(m)is int and m>=0 and (m==0 or isqrt(m)**2!=m)
    doc=json.loads(raw,object_pairs_hook=strict)
    assert set(doc)=={'k','layers'}and type(doc['k'])is int and doc['k']==5
    layers=doc['layers']
    assert [len(z)for z in layers]==[126,179,width] and layers[0]==standard()
    assert all(len(s)==4 and min(s)>=0 and sum(s)==1 for s in (p,q))
    amounts=set()
    for seq in layers:
        for item in seq:
            for k,val in item.items():
                for row in ([val] if k.endswith('skip') else val):
                    amounts.update(row.values())
    frac={s:parts(s)for s in amounts}
    assert m or not any(b for a,b in frac.values())
    D=lcm(*(x.denominator for v in frac.values()for x in v))
    numbers={s:tuple(int(x*D)for x in v)for s,v in frac.items()}
    for s,(a,b)in frac.items():
        assert numbers[s]==(a*D,b*D)
    one=(D,0)
    def layer(j,n):return tuple(zip(*(decode(row,n,one,numbers,m)for row in layers[j]),strict=True))
    start,f=layer(0,179)
    mid,take=layer(1,width)
    end,credit=layer(2,0)
    branches=tuple(zip(*take,strict=True))
    def match(obs,w,power):
        law,den,cap=target(w)
        assert obs.keys()==law.keys() and all((v*power,0)==mul(obs[k],den) for k,v in law.items())
        return den,cap
    counts=Counter()
    seen=[set(),set(),set()]
    n=0
    worst=F()
    total=F()
    for i,w in enumerate(Y):
        seen[0].add(i)
        match(start[i],w,D)
        multi=factorial(5)//prod(factorial(w.count(c))for c in A)
        counts[6]+=5*multi
        for t in A:
            mu=f[i][t]
            seen[1].update(mu)
            z=tuple(sorted(w+(t,)))
            match(mix(mu,mid,m),z,D**2)
            counts[7]+=5*multi
            for b in A:
                rho=mix(mu,branches[b],m)
                seen[2].update(rho)
                den,cap=match(mix(rho,end,m),tuple(sorted(z+(b,))),D**3)
                a,r=mix(rho,credit,m)[0]
                assert r==0
                paid=336*(F(cap,den)-F(a,D**3))
                assert paid==scaled(z,t,b,p,q) and paid>=0
                total+=paid*multi
                worst=max(worst,paid)
                counts[8]+=5*multi
                n+=1
    assert [len(v)for v in seen]==[126,179,width]
    assert counts=={j:5**j for j in (6,7,8)}and n==3150
    assert total/(336*5**7)==F(48,15625) and worst/336==F(17,252)
    print('PASS width',width,'peak 17/252 mean 48/15625',sha256(raw).hexdigest(),
          'quadratic',sum(bool(b)for a,b in frac.values()),'histories',n)
    return True

def builder(d):
    doc,axes=family['build'](d)
    family['slopes'](axes,d)
    assert all(t==1 and len(v)==8 for t,l,c,j,*v in axes)
    def use(p,q):
        assert all(len(s)==4 and min(s)>=0 and sum(s)==1 for s in (p,q))
        obj=copy.deepcopy(doc)
        for t,l,c,j,*v in axes:
            row=obj['layers'][2][l]
            m=row['skip']if c<0 else row['read'][c]
            key=str(j)
            value=num(m.get(key,0))+sum(num(a)*b for a,b in zip(v,p+q,strict=True))
            assert 0<=value<=1
            if value:m[key]=str(value)
            else:m.pop(key,None)
        return obj
    return use

def test():
    one=(F(0),F(1),F(0),F(0))
    p=(F(0),F(2,7),F(1,7),F(4,7))
    q=(F(2,13),F(),F(4,13),F(7,13))
    assert not positive(zero) and positive((-255,1)) and positive((256,-1))
    assert not positive((255,-1)) and not positive((-256,1))
    assert times((255,-1),(255,1))==(-496,0)
    for d in [H,F(379,40),F(28,3),F(5)]:
        use=builder(d)
        for P,Q in [(one,one),(p,q)]:
            obj=use(P,Q)
            raw=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
            verify(raw,P,Q)
    print('PASS exact direct replay: four settings, two profiles each')

if __name__=='__main__':test()
