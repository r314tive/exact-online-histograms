"""Exact backward verification of the public-clock JSON. CPython >= 3.10, stdlib.
No imports from the construction, supplement, or forward verifiers.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb, lcm, prod
from pathlib import Path
import copy, json, platform, re, sys

def need(ok, problem):
    if not ok: raise ValueError(problem)

def unique(items):
    need(len(dict(items)) == len(items), 'duplicate key')
    return dict(items)

def scaled(layer):
    denom=1
    def parse(m):
        nonlocal denom
        need(type(m)==dict, 'invalid measure')
        for s in m.values():
            need(type(s)==str and re.fullmatch('[1-9][0-9]*(/[1-9][0-9]*)?',s), 'invalid rational')
            denom=lcm(denom,Fraction(s).denominator)
    for row in layer:
        for m in row.values():
            for d in m if type(m)==list else [m]: parse(d)
    return denom

def changed(h,c,delta=1):
    return h[:c]+(h[c]+delta,)+h[c+1:]

def verify(doc):
    need(type(doc)==dict and set(doc)=={'k','layers'},'shape')
    k=doc['k']; layers=doc['layers']
    need(type(k)==int and 3<=k<=5,'k')
    need(type(layers)==list and len(layers)==3 and all(type(x)==list and x for x in layers),'layers')
    widths=list(map(len,layers))
    alphabet=range(k); u=(1,)*k
    hists=[tuple(w.count(i) for i in alphabet) for w in combinations_with_replacement(alphabet,k)]
    need(widths[0]==len(hists),'wrong number of initial states')
    ds=list(map(scaled,layers))
    local=[]; reach=[set(range(widths[0])),set(),set()]
    for t,layer in enumerate(layers):
        d=ds[t]
        def ints(m,bound):
            out={}
            for key,val in m.items():
                need(re.fullmatch('0|[1-9][0-9]*',key) and int(key)<bound,'bad index')
                q=Fraction(val)*d
                need(q.denominator==1 and q>0,'mass')
                out[int(key)]=q.numerator
            return out
        L=[]
        for i,row in enumerate(layer):
            fields={'skip','read'}
            if t!=2: fields.update(('next_skip','next_read'))
            need(type(row)==dict and set(row)==fields,'bad fields')
            def law(prefix,bound):
                s=ints(row[prefix+'skip'],bound)
                reads=row[prefix+'read']
                need(type(reads)==list and len(reads)==k,'letter count')
                r=[ints(x,bound) for x in reads]
                need(all(sum(s.values())+sum(x.values())==d for x in r),'row sum')
                return s,r
            skip,read=law('',widths[0])
            old=[]
            for c,dist in enumerate(read):
                need(all(hists[y][c]>0 for y in dist),'a read omitted the letter')
                old.append({changed(hists[y],c,-1):w for y,w in dist.items()})
            # For each possible w select its largest pre-letter mass.
            pre=sum(min(m.get(w,0) for m in old) for w in old[0])
            output={('s',hists[y]):w for y,w in skip.items()}
            for c,dist in enumerate(old): output.update({(c,y):w for y,w in dist.items()})
            if pre: output['p']=pre
            nexts=[]
            if t!=2:
                s,r=law('next_',widths[t+1])
                need(sum(s.values())==sum(skip.values()),'decision depends on stopping')
                for c in alphabet:
                    weights=Counter(s)
                    weights.update(r[c])
                    if i in reach[t]: reach[t+1].update(weights)
                    nexts.append(weights)
            L.append((output,nexts))
        local.append(L)
    @cache
    def poly(z):
        # Coefficients of product_j (1+x_j)^z_j by binary include/exclude recursion.
        if not any(z): return {(0,)*k:1}
        j=next(j for j in alphabet if z[j])
        prev=poly(changed(z,j,-1))
        out=prev.copy()
        for v,w in prev.items():
            if sum(v)<k:
                x=changed(v,j)
                out[x]=out.get(x,0)+w
        return out
    @cache
    def ideal(z):
        coeff=poly(z)
        F=min(coeff.get(changed(u,c,-1),0) for c in alphabet)
        ref={('s',y):v for y,v in coeff.items() if sum(y)==k}
        if F: ref['s',u]=ref.get(('s',u),0)+F
        for y,v in coeff.items():
            if sum(y)==k-1:
                for c in alphabet:
                    amount=v-(F if changed(y,c)==u else 0)
                    if amount: ref[c,y]=amount
        return ref,comb(sum(z),k-1)-k*F,comb(sum(z)+1,k)
    def back(laws,row):
        out={}
        for j,w in row.items():
            for y,v in laws[j].items(): out[y]=out.get(y,0)+v*w
        return out
    results=[]; losses={}; tested=0
    for t in range(3):
        mass=prod(ds[:t+1]); distribution=Counter()
        for suffix in product(alphabet,repeat=t):
            # One reverse propagation for every stopping layer and observed suffix.
            laws=[p for p,_ in local[t]]
            for j in reversed(range(t)):
                laws=[back(laws,nexts[suffix[j]]) for _,nexts in local[j]]
            for i,h in enumerate(hists):
                z=h
                for c in suffix: z=changed(z,c)
                ans,best,bins=ideal(z)
                protocol=laws[i].copy()
                prep=protocol.pop('p',0)
                need(protocol.keys()==ans.keys() and all(v*bins==ans[y]*mass for y,v in protocol.items()),
                     ('incorrect joint response',t,h,suffix))
                loss=Fraction(best,bins)-Fraction(prep,mass)
                need(loss>=0,'preparation beyond optimum')
                distribution[loss]+=1
                losses[i,suffix]=loss+(losses[i,suffix[:-1]] if t else 0)
                tested+=k
        results.append({str(x):distribution[x] for x in sorted(distribution)})
    return dict(widths=widths,maximum=max(widths),reached=list(map(len,reach)),denominators=ds,
                stops=tested,terminal=widths[0]*k**3,deficit_histograms=results,
                worst_sum=str(max(losses.values())))
def negatives(doc):
    def reject(d):
        try: verify(d)
        except ValueError as exc: return str(exc)
        raise ValueError('negative control passed')
    a=copy.deepcopy(doc)
    row=a['layers'][0][0]
    row['next_skip']={}
    for dist in row['next_read']:
        for idx in dist: dist[idx]='1'
    b=copy.deepcopy(doc)
    p,q=b['layers'][0][:2]
    for key in ('next_read','next_skip'):p[key],q[key]=q[key],p[key]
    return reject(a),reject(b)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version.split()[0])
    for name in sys.argv[1:]:
        data=Path(name).read_bytes()
        doc=json.loads(data,object_pairs_hook=unique)
        print(name,sha256(data).hexdigest(),json.dumps(verify(doc)),flush=True)
        print('negative controls rejected',negatives(doc))
