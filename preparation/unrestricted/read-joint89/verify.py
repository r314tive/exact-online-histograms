"""Replay of rational endpoints or interpolated machines, adapted from joint189/verify.py.

Based on the project's cold190/verify-slice.py with additional assertions on
row distances and price, applied to width 189.

Use one integer scale. Check affine nonnegativity on the whole product,
true simultaneous preparations and exact skip/read outputs. No imports
from other proof scripts. No sampling or LP solving.
"""
from pathlib import Path
from itertools import combinations as choose, combinations_with_replacement as cwr, product
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from functools import cache
from math import lcm, factorial, prod, comb
import os, json, sys, platform

if not __debug__:
    raise SystemExit("use python3 -IBS verify.py")
print(platform.platform(), platform.machine(), sys.version, "nice", (os.nice(0) if hasattr(os,'nice') else 'n/a'))
here=Path(__file__).resolve().parent
def read(file):
    payload=file.read_bytes()
    print(sha256(payload).hexdigest(),file.name)
    def unique(kv):
        assert len(dict(kv))==len(kv)
        return dict(kv)
    return json.loads(payload,object_pairs_hook=unique)
def verify(doc,table,lp_target,lq_target):
    size=len(doc["layers"][2])
    price=14
    assert size in (188,189)
    source=read(here.parent/'refute180/step186/static187.json')
    original=read(here.parents[1]/'exact/data/machine179.json')
    assert doc['k']==5 and set(doc)=={'k','layers'}
    R0,R1,L=doc['layers']
    assert [len(z) for z in [R0,R1,L]]==[126,179,size]
    assert source["layers"][0]==R0 and original["layers"][0]==R0
    assert all((x["skip"],x["read"])==(y["skip"],y["read"]) for x,y in zip(R1,source["layers"][1],strict=True))
    edits={(k,c)for k,(x,y)in enumerate(zip(R1,source["layers"][1],strict=True))for c in range(-1,5)if (x["next_skip"]if c<0 else x["next_read"][c])!=(y["next_skip"]if c<0 else y["next_read"][c])}
    assert edits
    print('PASS transition changes',len(edits))
    A=range(5)
    Y=list(cwr(A,5))
    indices={y:j for j,y in enumerate(Y)}
    V=list(cwr(A,4))
    U=tuple(A)
    def word(*w):return tuple(sorted(w))
    axes={}
    for t,l,c,j,*v in table:
        assert t==1 and 0<=l<size and -1<=c<5 and 0<=j<126 and len(v)==8
        val=list(map(Q,v))
        assert any(val) and sum(val[:4])==sum(val[4:])==0
        assert (l,c,j) not in axes
        axes[l,c,j]=val
    def all_rows(row):
        assert set(row) in [{'skip','read'},{'skip','read','next_skip','next_read'}]
        for k,data in row.items():
            if k.endswith('skip'):
                yield data
            else:
                assert len(data)==5
                yield from data
    D=lcm(1,*(Q(v).denominator for layer in (R0,R1,L) for row in layer for m in all_rows(row) for v in m.values()),
          *(v.denominator for row in axes.values() for v in row))
    def number(s):
        v=Q(s)*D
        assert v.denominator==1
        return v.numerator
    print('Common integer scale:',D)
    def decode(row,links=0):
        assert ('next_skip'in row)==bool(links)
        assert ('next_read'in row)==bool(links)
        out={}
        if links:trans=[]
        for c,r in [(-1,row['skip']),*enumerate(row['read'])]:
            total=0
            for key,x in r.items():
                j=int(key)
                assert str(j)==key and 0<=j<126 and (c<0 or c in Y[j])
                out[c,j]=m=number(x)
                assert 0<m<=D
                total+=m
            if c<0:
                skips=total
            else:
                assert total+skips==D
            if links:
                r=row['next_skip'] if c<0 else row['next_read'][c]
                edges={int(j):number(v) for j,v in r.items()}
                assert all(0<=j<links and v>0 for j,v in edges.items())
                assert sum(edges.values())==total
                if c<0:
                    xskip=edges
                else:
                    trans.append(Counter(edges)+Counter(xskip))
        if links:return out,trans
        return out

    first,T0=zip(*(decode(row,179) for row in R0))
    mid,T1=zip(*(decode(row,size) for row in R1))
    last=list(map(decode,L))
    T1=list(zip(*T1))
    P=range(4)
    corners=list(product(P,P))
    zeros=(0,)*9
    def add(*x):return tuple(map(sum,zip(*x))) if x else zeros
    def at(v,i,j):return v[0]+v[1+i]+v[5+j]
    def lo(v):return v[0]+min(v[1:5])+min(v[5:9])
    def minus(a,b):return tuple(x-y for x,y in zip(a,b))
    def affine(l,c,j):
        return (last[l].get((c,j),0),*map(number,axes.get((l,c,j),(0,)*8)))
    prepared=[]
    variation=[set(),set()]
    directions=[[{} for _ in L] for _ in range(8)]
    for (l,c,j),v in axes.items():
        for k,x in enumerate(v):
            if x:directions[k][l][c,j]=number(x)
    globalL=Q(0)
    pmax=Counter()
    Lq=Q(0)
    for l,raw in enumerate(last):
        support=set(raw)|set().union(*(set(d[l])for d in directions))
        assert support==set(raw) # nonnegative affine function, centre positive
        out={key:affine(l,*key)for key in support}
        assert all(lo(v)>=0 for v in out.values())
        for c in A:
            assert add(*(v for (k,_),v in out.items()if k in (-1,c)))==(D,)+(0,)*8
        for j in {j for _,j in support}:
            vals=[add(out.get((-1,j),zeros),out.get((c,j),zeros))for c in A]
            assert min(vals,key=lambda v:v[0])==out.get((-1,j),zeros)
            for value in vals:
                if any(value[1:5]):variation[0].add(l)
                if any(value[5:9]):variation[1].add(l)
        if l in variation[0]|variation[1]:
            for c in A:
                vals=[add(out.get((-1,j),zeros),out.get((c,j),zeros))for j in {j for _,j in support}]
                def osc(i,j):return Q(sum(abs(t[i]-t[j])for t in vals),2*D)
                lp=max(osc(i,j) for i,j in choose(range(1,5),2))
                lq=max(osc(i,j) for i,j in choose(range(5,9),2))
                Lq=max(Lq,lq)
                globalL=max(globalL,lp+lq)
                if lp:pmax[l]=max(pmax[l],lp)
        credit=[]
        for v in V:
            vals=[out.get((c,indices[word(*v,c)]),zeros) for c in A]
            winner=min(vals,key=lambda w:w[0])
            assert all(lo(minus(z,winner))>=0 for z in vals)
            credit.append(winner)
        prepared.append(add(*credit))
    print("PASS all label laws, all 16 corners, common preparation minima",len(L)*len(V))
    print("p movers",len(variation[0]),sorted(variation[0]))
    print("q movers",len(variation[1]),sorted(variation[1]))
    assert len(variation[0])==price and all(166<=l<=188 for l in variation[0])
    assert variation[1]=={167+5*j+k for j in P for k in (0,1)}
    assert len(variation[0]|variation[1])==22
    eligible=[]
    for k,i in zip((44,33,26,20),range(4),strict=True):
        # A T_j free contribution at input c is forbidden outside N_i
        # and P*_i. The input separation between those two also excludes sharing.
        marker=str(167+5*i)
        used={(s,c)for s,row in enumerate(R1)for c in range(-1,5)
              if marker in (row['next_skip']if c<0 else row['next_read'][c])}
        assert used=={(k,0)}
        for other in set(R1[k]['next_read'][0])-{marker}:
            assert any(other in row['next_skip']or any(other in m for m in row['next_read'][1:])for row in R1)
        eligible.append(Q(123,2)*Q(R1[k]['next_read'][0][marker]))
    print('q capacity',list(map(str,eligible)),'Lq',Lq,'L upper',globalL)
    assert Lq==Q(3,4)/min(eligible)==lq_target
    print("Lp per label",[(l,str(x)) for l,x in pmax.items()])
    assert globalL==max(pmax.values())==lp_target

    @cache
    def law(z):
        # Uniform choice among subsets. Extra skip is the common minimum
        # of the five laws containing the new position.
        phi=min(sum(1 for h in choose(z,4) if h==tuple(k for k in A if k!=i))for i in A)
        ret=Counter({(-1,indices[y]):m for y,m in Counter(choose(z,5)).items()})
        if phi:ret[-1,indices[U]]+=phi
        for x,m in Counter(choose(z,4)).items():
            for c in A:
                y=word(*x,c)
                n=m-(phi if y==U else 0)
                assert n>=0
                if n:ret[c,indices[y]]+=n
        den=comb(len(z)+1,5)
        assert all(sum(val for (a,j),val in ret.items()if a in (-1,c))==den for c in A)
        return ret,den,phi
    def mix(mu,collection):
        row=Counter()
        for j,m in mu.items():
            for k,r in collection[j].items():row[k]+=m*r
        return row
    def testlaw(actual,z,scale):
        target,n,phi=law(z)
        assert actual.keys()==target.keys() and all(v*n==scale*target[k] for k,v in actual.items())
        return phi

    def d6(w,t,b,i,j):
        # Six times the target scaled deficit d=336*delta.
        h=word(*w,t)
        if len(set(h))==5:
            r=next(k for k in A if h.count(k)==2)
            if r==0:return 136 if b==0 else 24
            if b!=r:return 0
            return 64 if t in (0,r) else 32
        if len(set(h))==4 and h.count(0)>=2:
            x=next(k for k in A if k not in h)
            z=h.count(0)
            return z*((16+2*(j+1==x) if b==0 else 7 if b==x else 8)+8*(i+1==x))
        return 0
    freq=[set(),set(),set()]
    total=Counter()
    peak=Counter()
    counts=Counter()
    shape=Counter()
    K=(44,33,26,20)
    for a,w in enumerate(Y):
        freq[0].add(a)
        mul=factorial(5)//prod(factorial(w.count(c)) for c in A)
        testlaw(first[a],w,D)
        counts[6]+=5*mul
        for t in A:
            mu=T0[a][t]
            freq[1].update(mu)
            hist=word(*w,t)
            testlaw(mix(mu,mid),hist,D**2)
            counts[7]+=5*mul
            shape[tuple(Q(mu.get(k+j,0)*672,D*f) for k in K for j,f in enumerate((41,46)))]+=1
            for b in A:
                nu=mix(mu,T1[b])
                freq[2].update(nu)
                assert sum(nu.values())==D**2
                phi=testlaw(mix(nu,last),word(*hist,b),D**3)
                for vec in directions:
                    assert not any(mix(nu,vec).values())
                prep=add(*(tuple(x*m for x in prepared[k])for k,m in nu.items()))
                for i,j in corners:
                    unscaled=6*(35-5*phi)*D**3 - 336*at(prep,i,j)
                    assert 6*unscaled==d6(w,t,b,i,j)*D**3
                    total[i,j]+=unscaled*mul
                    peak[i,j]=max(peak[i,j],unscaled)
                counts[8]+=5*mul
    assert [len(s)for s in freq]==[126,179,size]
    assert counts=={c:5**c for c in range(6,9)}
    assert {Q(x,D**3*336*5**7)for x in total.values()}=={Q(48,15625)}
    assert {Q(x,D**3*336)for x in peak.values()}=={Q(17,252)}
    print("PASS exact stops 6,7,8 on all ordered words by multiplicity",sorted(counts.items()))
    print("PASS 3150 prefix representatives x 16 deficit profiles, all means 48/15625, all peaks 17/252")
    print("Reachable sizes",list(map(len,freq)))
    print('PASS width',size,'and prices',price,'for each fixed q, 22 on the product')



if __name__=='__main__':
    for name,p,q in [('../joint188/joint188',Q(2,3),Q(1,44)),
                     ('../joint189/joint189',Q(3,4),Q(3,134)),
                     ('left189',Q(3,4),Q(3,134)),
                     ('half189',Q(1,2),Q(1,44)),
                     ('asym189',Q(1,2),Q(1,44))]:
        print('BEGIN',name)
        verify(read(here/(name+'.json')),read(here/(name+'-axes.json')),p,q)


