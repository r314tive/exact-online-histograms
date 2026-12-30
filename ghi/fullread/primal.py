"""Verify the rational primal/dual certificates on labelled histograms.

No LP solver, group order, or source generator is needed. The primal
variables encode an average nonnegative mass missing one position. They
are not asserted to be read/skip probabilities of any policy.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial,prod,comb
import json

DIR=Path(__file__).resolve().parent
CLASSES=('00005','00014','00023','00113','00122','01112','11111')
MODES=('mean','peak')


def check(ok,*why):
    if not ok:
        raise ValueError(why)


def vectors(n):
    for w in combinations_with_replacement(range(5),n):
        x=tuple(w.count(a) for a in range(5))
        yield x,factorial(n)//prod(map(factorial,x))


def grow(x,i):
    return tuple(a+(j==i) for j,a in enumerate(x))


def unique(items):
    d=dict(items)
    check(len(d)==len(items),'duplicate field')
    return d


def unpack(data):
    check(set(data)==set(CLASSES),'classes')
    out={}
    for key in CLASSES:
        f=tuple(map(int,key))
        out[f]={}
        check(set(data[key])==set(MODES),'modes')
        for mode,rec in data[key].items():
            check(set(rec)=={'value','dual','primal'},'fields')
            def table(name):
                return {tuple(map(int,t.split(' '))):F(v) for t,v in rec[name].items()}
            out[f][mode]=F(rec['value']),table('dual'),table('primal'),None
    return out


def load():
    return unpack(json.loads((DIR/'deletion.json').read_text('ascii'),object_pairs_hook=unique))


def verify_one(f,records,mode):
    def canonical(z):
        return tuple(v for a,v in sorted((a,a+b) for a,b in zip(f,z,strict=True)))
    def covered(z):
        return all(a+b>0 for a,b in zip(f,z,strict=True))
    val,prices,primal,_=records
    check(set(prices)=={canonical(z) for z,_ in vectors(9) if covered(z)},'dual roster')
    check(set(primal)=={canonical(z) for z,_ in vectors(8) if covered(z)},'primal roster')
    check(all(v>=0 for v in primal.values()),'negative residual')
    P=lambda x:prices.get(canonical(x),F(-4))
    for z,_ in vectors(8):
        check(sum(P(grow(z,i)) for i in range(5))<=0,'line',f,mode,z)
    point,total,cost,rate=0,0,0,0
    for z,count in vectors(9):
        x=tuple(a+b for a,b in zip(f,z,strict=True))
        h=prod(x)+min(prod(x[:i]+x[i+1:]) for i in range(5))
        r=F(h)
        for i,k in enumerate(z):
            if k:
                prev=z[:i]+(k-1,)+z[i+1:]
                r-=k*primal.get(canonical(prev),0)
        check(r>=0,'negative joint mass',f,z)
        total+=r*count
        point=max(point,r)
        cost+=h*count*P(z)
        rate+=count*max(0,P(z))
    if mode=='mean':
        check(max(prices.values())<=1,'mean normalisation')
        check(cost==total==val*comb(15,5)*5**9,'mean price',f)
    else:
        check(rate==1,'peak normalisation')
        check(cost==point==val*comb(15,5),'peak price',f)
    return val


def verify(values,verbose=True):
    counts=Counter()
    for x,number in vectors(5):
        counts[tuple(sorted(x))]+=number
    check(sum(counts.values())==3125 and counts.keys()==values.keys(),'start roster')
    mean,peak=0,0
    for f in sorted(counts):
        v,m=[verify_one(f,values[f][k],k) for k in MODES]
        mean+=counts[f]*v/3125
        peak=max(peak,m)
        if verbose:
            print(''.join(map(str,f)),counts[f],v,m)
    check(mean==F(9336101934552,68741768798828125),'joint mean')
    check(peak==F(2994520,2654090439),'joint max')
    if verbose:
        print('PASS 7 classes, two objectives, 3465 labelled deletion contexts and 5005 last prefixes per objective')
        print('mean',mean,'peak',peak)


if __name__=='__main__':
    data=load()
    verify(data)
    for mode in MODES:
        f=(1,1,1,1,1)
        for index in (1,2):
            test=load()[f][mode]
            k=min(test[index])
            test[index][k]+=F(1,10**18)
            try:
                verify_one(f,test,mode)
            except ValueError:
                print('REJECT',mode,('dual' if index==1 else 'primal'),'plus 1e-18')
            else:
                raise ArithmeticError('mutation accepted')
