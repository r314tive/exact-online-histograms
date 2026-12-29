"""Count the proposed rows and representatives by orbit counting, independently of generator code."""
from itertools import permutations
from math import comb
import json

def fixed_hist(p,t):
    # A fixed count vector is constant on each cycle.
    seen=set()
    a=[1]+[0]*t
    for i in range(len(p)):
        if i in seen:continue
        k=0
        while i not in seen:
            k+=1
            seen.add(i)
            i=p[i]
        for j in range(k,t+1):a[j]+=a[j-k]
    return a[t]

def counts(s):
    group=[p for p in permutations(range(5)) if all(s[i]==s[j] for i,j in enumerate(p))]
    b={'50000':7,'41000':6}.get(s,5)
    split=s in ('22100','21110','11111')
    atoms=0
    reps=[]
    contexts=[]
    for t in range(10):
        prefix=split and t<=b
        h=0 if prefix else min(b,t)
        d=t-h
        atoms+=comb(h+5,5)*6**d-comb(h+4,4)*5**d
        contexts.append(comb(h+4,4)*5**d)
        total=sum(fixed_hist(p,h)*sum(i==j for i,j in enumerate(p))**d for p in group)
        n,r=divmod(total,len(group))
        assert not r
        reps.append(n)
    return dict(P=atoms, X=sum(contexts), representatives=sum(reps), edges=5*sum(reps[:-1]),
                concreteEdges=5*sum(contexts[:-1]), symmetry=atoms*sum(i==j for i,j in zip(s,s[1:])))
if __name__=="__main__":
    data={s:counts(s) for s in '50000 41000 32000 31100 22100 21110 11111'.split()}
    data['total']={k:sum(v[k] for v in data.values()) for k in data['50000']}
    print(json.dumps(data,indent=2))
