"""Independent check from the terminal table and position counts.

Relative paths start here. No optimization data is read.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm
from collections import Counter
import runpy,sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
reader=runpy.run_path(str(here/'verify194'/'check.py'))
A,I,SKIP,PRE,U,rank=[reader[j] for j in ('C','I','SKIP','PRE','U','rank')]
def unit(t):
    if type(t)==dict:return lcm(*(unit(x) for x in t.values()))
    if type(t)==list:return lcm(*(unit(x) for x in t))
    assert type(t)==str
    return Q(t).denominator
def parse(src):
    d=reader['load'](src)
    assert set(d)=={'k','layers'} and d['k']==5
    a,b,c=d['layers']
    n=len(c)
    assert [len(a),len(b)]==[126,179]
    u,v=unit(b),unit(c)
    mid,tr=reader['read_layer'](b,u,n)
    lab,_=reader['read_layer'](c,v,0)
    assert {j for t in tr.values() for j in t}==set(lab)
    br={k:reader['mixture'](z,lab) for k,z in tr.items()}
    for k,z in tr.items():
        assert sum(z.values())==sum(x for (tag,w),x in mid[k[0]].items() if tag==k[1] or tag==PRE and k[1]>=0)
    return a,b,mid,lab,tr,br,u,v
def pure(row):return all(c<0 and w!=A for c,w in row)
def cost(vector,w,unit):
    expected,oracle,den=reader['wanted'](w)
    computed=reader['raw'](vector)
    assert computed.keys()==expected.keys()
    assert all(computed[k]*den==x*unit for k,x in expected.items())
    loss=Q(oracle,den)-Q(reader['prep'](vector),unit)
    assert loss>=0
    return loss
def report(src):
    old,aold,aa,la,ta,ba,s,t=parse('exact/data/machine179')
    choices=reader['prefixes']([old,aold,la])
    a,b,mid,lab,tr,br,u,v=parse('unrestricted/'+src)
    assert a==old and len(tr)==len(ta)==1049
    assert all((x['skip'],x['read'])==(y['skip'],y['read']) for x,y in zip(b,aold,strict=True))
    assert set(br)==set(ba)
    active={j for ab,z in tr.items() if pure(br[ab]) for j in z}
    exact={j for j,z in lab.items() if pure(z)}
    assert active<=exact
    pbr={k:z for k,z in br.items() if pure(z)}
    nonsat=[k for k,z in br.items() if reader['split'](reader['raw'](z))!=z]
    print('labels',len(lab),'pure',len(exact),'on pure branches',len(active),'pure branches',len(pbr),'unsaturated',len(nonsat))
    print('ranks pure',rank(pbr.values()),'all',rank(br.values()),'labels',rank(lab.values()))
    total=peak=0;counts=Counter();prices={}
    for h,z,mu,m in choices:
        w=reader['hist'](h,z)
        assert not cost(reader['mixture'](mu,mid),w,reader['L6']*u)
        for c in A:
            y=reader['hist'](w,c)
            weights={(j,k):x for j,x in mu.items() for k in (SKIP,c) if (j,k) in br}
            new=cost(reader['mixture'](weights,br),y,reader['L6']*u*v)
            orig=cost(reader['mixture'](weights,ba),y,reader['L6']*s*t)
            prices[h,z,c]=new
            total+=5*m*new
            peak=max(peak,new)
            counts['better' if new<orig else 'worse' if new>orig else 'same']+=5*m
    assert total/5**8==Q(48,15625) and peak==Q(17,252)
    assert sum(counts.values())==5**8 and len(prices)==3150
    p=[];q=[]
    for i in I:
        w=tuple([0]*3+[j for j in I if j!=i])
        h,z=next((h,z) for h,z,c in prices if reader['hist'](h,z)==w)
        p.append((336*prices[h,z,i]-Q(7,2))/4)
        q.append(336*prices[h,z,0]-8-4*p[-1])
    assert sum(p)==sum(q)==1 and min(p+q)>=0
    for (h,z,c),x in prices.items():
        w=h+(z,)
        if len(set(w))==4 and w.count(0)>=2:
            i,=set(A)-set(w)
            assert 336*x==Q(w.count(0),3)*(4*p[i-1]+(8+q[i-1] if c==0 else Q(7,2) if c==i else 4))
        else:assert x==Q(reader['loss_formula'](h,z,c,0,0),4032)
    print('profile',*map(str,p),'and',*map(str,q))
    print('PASS 390625 words, peak',peak,'mean',total/5**8,dict(sorted(counts.items())))
    return p,q
if __name__=='__main__':
    if not sys.argv[1:]:raise SystemExit('supply at least one path without .json')
    for s in sys.argv[1:]:report(s)
