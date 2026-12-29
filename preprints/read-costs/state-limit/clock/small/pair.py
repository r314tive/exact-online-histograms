"""Refactor the first layer for the small alphabets."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache,reduce
from operator import and_
from itertools import combinations
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import finite,export
S,P,R,O,H=finite.S,finite.P,finite.R,finite.O,finite.H
move=finite.change
original=finite.kernels

def add(*terms):
    out=Counter()
    for x in terms:
        n,q=x if isinstance(x,tuple) else (1,x)
        out.update({k:v*n for k,v in q.items()})
    return out

def checked(q):
    assert q.total()==1 and min(q.values())>=0,q
    return +q

def union(q):
    r=Counter()
    for (act,t),v in q.items():r[t]+=v
    return r

def restore(q,act):
    return Counter({(act,t):v for t,v in q.items()})

def kernels(k):
    first,second,final=original(k)
    u=(1,)*k
    M=(k+2)*(k+3)
    def h(i,g):return move(move(u,i,-1),g)
    def mask(i,g):return (H,h(i,g),None)
    def pair(i,j,s):return ('pair',i,tuple(sorted((j,s))))
    def corr(i,j):
        ds=[t for t in range(k) if t not in (i,j)]
        rows=Counter()
        if k==3:return rows
        for t in ds:
            rows[S,h(t,j)] += Q(1) if k==5 else Q(2,5)
        for t,l in combinations(ds,2):
            rows[P,move(h(t,j),l,-1)] -= Q(1) if k==5 else Q(8,5)
        if k==4:rows[S,u]+=Q(4,5)
        assert not rows.total()
        return rows
    @lru_cache(None)
    def layer0(q,a):
        stop,dest=first(q,a)
        out=Counter()
        for (f,l),v in dest.items():
            if l[0]=='group':
                _,i,(j,s),_=l
                out[R,pair(i,j,s)]+=v/2
                out[R,mask(i,j)]+=v/4
                out[R,mask(i,s)]+=v/4
            elif l[0]==H and q.count(0)==1 and f==R and q[a]==1:
                i=q.index(0);j=q.index(2)
                out[R,pair(i,j,a)]+=2*v/k
                out[R,mask(i,a)]+=v/k
                for d in range(k):
                    if d not in (i,j,a):
                        out[R,(O,move(move(h(i,j),d,-1),a))]+=v/k
            else:out[f,l]+=v
        return checked(stop),checked(out)
    @lru_cache(None)
    def paired(i,j,s):
        label=('group',i,(j,s),k)
        stops=[];dest=[]
        for b in range(k):
            stop,base=second(label,b)
            stops.append(stop)
            subs=[union(layer1(mask(i,g),b)[1]) for g in (j,s)]
            dest.append(checked(add((2,union(base)),(Q(-1,2),subs[0]),(Q(-1,2),subs[1]))))
        common=reduce(and_,dest)
        assert common.total()>=Q(2,k+2)
        skip=add((Q(2,k+2)/common.total(),common))
        return [(checked(o),checked(add(restore(skip,S),restore(add(d,(-1,skip)),R)))) for o,d in zip(stops,dest)]
    @lru_cache(None)
    def layer1(label,b):
        if label[0]=='pair':
            _,i,(j,s)=label
            return paired(i,j,s)[b]
        stop,dest=second(label,b)
        if label[0]==H and label[1].count(0)==1 and label[1][b]==0:
            _,q,a=label
            j=q.index(2)
            assert a in (None,b,j)
            unit=Q(1,M) if a is None else Q(-1,k*M)
            dest=add(dest,(unit,restore(corr(b,j),R)))
        return checked(stop),checked(dest)
    return layer0,layer1,final
