"""Independent exact check of the public-clock JSON tables in Paper D.

No import from the repository. All table inputs are plain JSON.
Use the combinatorial formula for a given vector of counts, then propagate
the state law over all length-1 and length-2 *ordered* continuations. Test
the decision and response jointly; measure preparation separately.
"""
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial, prod
import sys, subprocess as sp, json, re, hashlib, platform, copy
if not __debug__: raise SystemExit("Assertions required")
def dictionary(items):
    result=dict(items)
    assert len(result)==len(items)
    return result
def load(raw):
    doc=json.loads(raw,object_pairs_hook=dictionary)
    assert set(doc)=={'layers','k'} and type(doc['k']) is int
    return doc
def add(y,i,n=1):
    return y[:i]+(y[i]+n,)+y[i+1:]
def measure(row,n):
    assert isinstance(row,dict)
    out={}
    for j,w in row.items():
        assert j==str(int(j)) and 0<=int(j)<n
        assert type(w)==str and re.fullmatch(r"[1-9]\d*(/[1-9]\d*)?",w,flags=re.ASCII)
        out[int(j)]=Q(w)
    return out
def common(read,counts):
    # Iterate through the first read row only. A positive contribution needs
    # a copy of symbol 0 there. All symbols must give the same old part.
    first=read[0]
    tot=Q(0)
    for i,val in first.items():
        assert counts[i][0]>0
        z=add(counts[i],0,-1)
        tot+=min(r.get(counts_index[counts][add(z,x)],0) for x,r in enumerate(read))
    return tot
counts_index={}
def mix(prob,measures):
    s=defaultdict(Q)
    for i,q in prob.items():
        for j,r in measures(i).items():s[j]+=q*r
    return dict(s)
def run(doc):
    k=doc['k']
    assert k in (3,4,5)
    alphabet=range(k)
    start=list(combinations_with_replacement(alphabet,k))
    hist=tuple(tuple(w.count(i) for i in alphabet) for w in start)
    counts_index[hist]={w:i for i,w in enumerate(hist)}
    n=len(start)
    sizes=tuple(map(len,doc['layers']))
    assert len(sizes)==3 and sizes[0]==n
    data=[]
    for level,layer in enumerate(doc['layers']):
        rows=[]
        for row in layer:
            assert set(row)==({'skip','read'}|({'next_skip','next_read'} if level<2 else set()))
            parts={}
            for prefix,num in [('',n)]+([('next_',sizes[level+1])] if level<2 else []):
                sk=parts[prefix+'skip']=measure(row[prefix+'skip'],num)
                rd=parts[prefix+'read']=[measure(r,num) for r in row[prefix+'read']]
                assert len(rd)==k
                assert all(sum(sk.values())+sum(rr.values())==1 for rr in rd)
                assert sum(sk.values())==sum(parts['skip'].values())
            for x,r in enumerate(parts['read']):
                assert all(hist[j][x] for j in r)
            parts['prepared']=common(parts['read'],hist)
            rows.append(parts)
        data.append(rows)
    @lru_cache(None)
    def joint(h):
        denom=comb(sum(h)+1,k)
        full=[]
        for x in alphabet:
            cnt=add(h,x)
            law={}
            for j,y in enumerate(hist):
                # Coefficient in product_i (1+t_i)^cnt_i divided by C(n,k)
                if all(a<=b for a,b in zip(y,cnt)):
                    v=prod(comb(b,a) for a,b in zip(y,cnt))
                    law[j]=Q(v,denom)
            assert sum(law.values())==1
            full.append(law)
        overlap={j:min(law[j] for law in full) for j in set.intersection(*(set(r) for r in full))}
        remainder=[{j:q-overlap.get(j,0) for j,q in law.items() if q!=overlap.get(j,0)} for law in full]
        return overlap,remainder,common(remainder,hist)
    reachable=[set(),set(),set()]
    rep=[0]*3
    mult=[0]*3
    peaks=[Q(0)]*3
    deficits={}
    def visit(h,state,word,weight,prev):
        t=len(word)-k
        assert sum(state.values())==1
        reachable[t].update(state)
        rows=data[t]
        overlap,remainders,b=joint(h)
        assert mix(state,lambda i:rows[i]['skip'])==overlap,('incorrect skip law',word)
        gap=b-sum(q*rows[i]['prepared'] for i,q in state.items())
        assert gap>=0
        peaks[t]=max(peaks[t],gap)
        if t==2: deficits[''.join(map(str,word))]=(prev+gap,weight*k)
        for x in alphabet:
            rep[t]+=1
            mult[t]+=weight
            assert mix(state,lambda i:rows[i]['read'][x])==remainders[x],('incorrect joint read law',word,x)
            if t==2:continue
            nxt=Counter(mix(state,lambda i:rows[i]['next_skip']))
            nxt.update(mix(state,lambda i:rows[i]['next_read'][x]))
            visit(add(h,x),dict(nxt),word+(x,),weight,prev+gap)
    for i,w in enumerate(start):
        visit(hist[i],{i:Q(1)},w,factorial(k)//prod(map(factorial,hist[i])),Q(0))
    assert tuple(map(len,reachable))==sizes
    assert rep==[n*k**i for i in (1,2,3)] and mult==[k**(k+i) for i in (1,2,3)]
    assert sum(w for _,w in deficits.values())==k**(k+3)
    return sizes,peaks,deficits,rep,mult

