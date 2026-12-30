"""Independent exact mass recovery by row elimination.

Use a scalar statistic of the output after 7th inputs 1 and 2, at last
input zero, plus the minimum read frequencies. No sampler libraries.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import Counter
import json
if not __debug__: raise RuntimeError("Enable assertions")
U=Path(__file__).resolve().parents[1]
def distinct(pairs):
    out=dict(pairs)
    assert len(out)==len(pairs)
    return out
def data(path):
    return json.loads(path.read_bytes(),object_pairs_hook=distinct)
first,middle,last=data(U/'search186'/'uniform190.json')['layers']
assert data(U.parent/'exact'/'data'/'machine179.json')['layers'][0]==first
assert list(map(len,(first,middle,last)))==[126,179,190]
H=list(combinations_with_replacement(range(5),5))
def row(rec,n=126):
    x={int(k):Q(v) for k,v in rec.items()}
    assert len(x)==len(rec) and all(0<=i<n and z>0 for i,z in x.items())
    return Counter(x)
def lin(n,tab):
    return sum((Counter({h:c*z for h,z in tab[t].items()}) for t,c in n.items()),Counter())
def rank(rows):
    piv={}
    for x in rows:
        a={i:q for i,q in x.items() if q}
        while a:
            j=min(a)
            if j not in piv:
                piv[j]={i:v/a[j] for i,v in a.items()}
                break
            x=a[j]
            for i,v in piv[j].items():
                a[i]=a.get(i,0)-x*v
                if not a[i]:del a[i]
    return len(piv)
mu=[row(d['next_skip'],179)+row(r,179) for d in first for r in d['next_read']]
assert len(mu)==630 and all(sum(d.values())==1 for d in mu)
A=data(U/'search186'/'uniform190-axes.json')
hit={int(x) for d in middle for b in (1,2) for x in d['next_read'][b]}
assert all(tag==1 and (l not in hit or c not in {-1,0}) for tag,l,c,y,*a in A)
dist={i:row(last[i]["skip"])+row(last[i]["read"][0]) for i in hit}
assert all(sum(r.values())==1 for r in dist.values())
law={}
for s,rec in enumerate(middle):
    x=1-sum(row(rec['next_skip'],190).values())
    assert x>0 and all(sum(row(t,190).values())==x for t in rec['next_read'])
    for b in (1,2):
        law[s,b]={y:q/x for y,q in lin(row(rec['next_read'][b],190),dist).items()}
        assert sum(law[s,b].values())==1
def moment(f):
    return [sum((3-2*b)*v*f(H[y]) for b in (1,2) for y,v in law[s,b].items())for s in range(179)]
def mul(g):
    return [{i:v*g[i] for i,v in m.items()} for m in mu]
def components(rows):
    piv={}
    for x in rows:
        a={i:q for i,q in x.items() if q}
        while a:
            j=min(a)
            if j not in piv:
                piv[j]={i:v/a[j] for i,v in a.items()}
                break
            x=a[j]
            for i,v in piv[j].items():
                a[i]=a.get(i,0)-x*v
                if not a[i]:del a[i]
    for j in sorted(piv,reverse=True):
        for i in sorted(piv):
            if i>=j: break
            if j not in piv[i]:continue
            u=piv[i][j]
            for k,v in piv[j].items():
                piv[i][k]=piv[i].get(k,0)-u*v
                if not piv[i][k]:del piv[i][k]
    comps=[]
    for i,x in piv.items():
        group=set(x)
        for t in comps[:]:
            if t&group:
                group|=t
                comps.remove(t)
        comps.append(group)
    return [([piv[i] for i in x if i in piv],x)for x in comps]
G={s for s in range(179) if middle[s]["next_skip"]}
I=[{i:q for i,q in r.items() if i in G}for r in mu]
M={i:moment(lambda h:h.count(i)) for i in range(5)}
def determinant(a):
    a=[row.copy() for row in a]
    n=len(a)
    out=Q(1)
    for j in range(n):
        k=next((k for k in range(j,n) if a[k][j]),None)
        if k is None:return Q()
        if j!=k:
            a[k],a[j]=a[j],a[k]
            out=-out
        out*=a[j][j]
        for k in range(j+1,n):
            c=a[k][j]/a[j][j]
            a[k]=[x-c*y for x,y in zip(a[k],a[j])]
    return out
def nullbasis(rows):
    for rr,x in components(rows):
        if len(x)==1: continue
        piv={min(t):t for t in rr}
        for f in sorted(x-piv.keys()):
            v={s:-y[f] for s,y in piv.items() if f in y}
            v[f]=Q(1)
            assert all(not sum(a*v.get(i,0) for i,a in row.items()) for row in rows)
            yield v
def check(m,j):
    rows=mu+mul(M[m])
    assert len(set(j))==len(j) and set(j).isdisjoint(G)
    dim=len(j)-1
    assert rank(rows)==179-dim
    v=list(nullbasis(rows))
    assert len(v)==rank(v)==dim
    B=[[a.get(i,Q()) for a in v]for i in j]
    coef=[(-1)**k*determinant(B[:k]+B[k+1:]) for k in range(len(j))]
    assert coef[0] and all(x*coef[0]>0 for x in coef)
    coef=[x/coef[-1] for x in coef]
    assert all(not sum(y*row[k] for y,row in zip(coef,B))for k in range(dim))
    assert rank(rows+[{i:Q(1)} for i in j])==179
    print('PASS count',m,'rank',179-dim,'active inequalities',j,'signed minors agree')
    print('positive relation',*(str(z) for z in coef))
def main():
    assert len(hit)==151 and len(A)==284
    assert len(G)==151 and rank(I)==134
    assert rank(mu)==139
    # Compare w10 and w20. For the zero count the exact inputs have
    # identical targets, so there is no nonzero right side.
    ref=[1-sum(row(rec['next_skip'],190).values()) for rec in middle]
    assert all(not sum(a*ref[i] for i,a in r.items()) for r in mul(M[0]))
    assert all(len(rr)==1 or (len(rr),len(x))==(34,74) for rr,x in components(mu))
    print('PASS 630 past laws rank 139; 151 interior probabilities rank 134')
    print('PASS 74-column component of rank 34; any single extra diagonal scaling has rank at most 173 together with mu')
    check(0,[24,30,36,38,46,108,113])
    check(1,[22,23,29,37,46,48,62,110])
    check(2,[22,23,24,30,31,36,48,153])
    from itertools import combinations
    for i,j in combinations(range(5),2):
        assert rank(mu+mul(M[i])+mul(M[j]))==179
    print('PASS any two distinct letter counts give rank 179 without inequalities')
if __name__=='__main__':main()
