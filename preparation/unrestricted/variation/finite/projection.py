"""Independent test of the listed inequalities, as opposed to their generator.
Construct all simple cycle sums and eliminate a different ordering of edge variables.
Prove direct necessity and reverse sufficiency separately via checked integer duals.
"""
from pathlib import Path
from itertools import combinations as choose, permutations,product
from math import gcd
from collections import Counter
import os,runpy,platform,time,sys
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
engine=runpy.run_path(str(here.parent/'envelope.py'))['feasible']
I=(1,2,3,4); E=tuple(choose(I,2))
def edge(i,j):return (min(i,j),max(i,j))
def other(*A):return tuple(i for i in I if i not in A)
def rows(g):
    text=(here.parent/'halfspaces.txt').read_text()
    out=[tuple(map(int,t.split()[2:])) for t in text.splitlines() if t.startswith('ROW '+str(g)+' ')]
    assert len(set(out))==len(out)==(20,30,96,67)[g-1]
    assert all(len(r)==15 and min(r[1:])>=0 and r[0]<0 for r in out)
    return out
def add(*a):return tuple(map(sum,zip(*a,strict=True)))
def neg(a):return tuple(-t for t in a)
def diff(a,*b):return add(a,*map(neg,b))
def prime(a):
    d=gcd(*a)
    return tuple(i//d for i in a) if d>1 else a
def system(g,normal=False):
    G=I[:g]
    F=[e for e in E if any(i in G for i in e)]
    n=15+len(F)
    col=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    O=(0,)*n; C=col[0]; U=dict(zip(I,col[1:5])); W=dict(zip(I,col[5:9]))
    V=dict(zip(E,col[9:15])); L=dict.fromkeys(E,O);L.update(zip(F,col[15:]))
    H={e:diff(C,L[e]) if e in F else O for e in E}
    dom=[diff(add(C,C),*U.values())]
    R=[]
    for e in E:
        i,j=e
        dom.append(diff(V[e],U[i],U[j]))
        for a,b in permutations(other(*e)):dom.append(diff(W[a],V[e],U[b]))
        R.extend([diff(V[e],L[e]),diff(V[e],L[e],H[other(*e)])])
        if e in F and (normal or not set(e)<=set(G)):R.append(diff(C,L[e]))
    for c in I:
        tri=other(c)
        ext=[e for e in E if c not in e]
        dom.append(diff(add(W[c],W[c]),*(V[e] for e in ext)))
        R.append(diff(W[c],*(L[e] for e in ext)))
        # Cover the max for each h by taking all endpoints. Each simple cycle
        # subtracts one r_i at most once and is monotone in each r_i.
        for flags in product(([1] if normal else [0,1]),repeat=3):
            h={i:H[edge(i,c)] if f else O for i,f in zip(tri,flags)}
            R.append(diff(W[c],*h.values()))
            r={i:h[i] if i in G else O for i in tri}
            arc={}
            for i,j,k in (tri,tri[1:]+tri[:1],tri[2:]+tri[:2]):
                arc[0,i]=r[i];arc[i,0]=O
                arc[k,i]=diff(U[j],r[k]);arc[j,i]=diff(L[edge(i,j)],r[j])
            for m in (2,3,4):
                for cyc in permutations((0,*tri),m):
                    # 0 -> i -> 0 says r_i >= 0. It is automatic for the true max,
                    # and must not be evaluated at the possibly negative endpoint.
                    if m==2 and 0 in cyc:continue
                    if min(cyc)==cyc[0]:
                        R.append(add(*(arc[i,j] for i,j in zip(cyc,cyc[1:]+cyc[:1]))))
    return set(R),set(dom),F
def sparse(r):return {j:a for j,a in enumerate(r) if a}
def dual(n,tests):
    # tests=(required rhs, normal). Homogenise by lambda>=1. All variables nonnegative.
    A=[(-t,sparse(v))for t,v in tests]
    sol,cert=engine(n,A)
    if sol is not None:
        assert len(sol)==n and min(sol)>=0
        assert all(sum(a*x for a,x in zip(v,sol,strict=True))>=t for t,v in tests)
        return sol
    assert cert and min(cert.values())>0 and max(cert)<len(tests) and min(cert)>=0
    assert sum(tests[i][0]*a for i,a in cert.items())>0
    assert all(sum(tests[i][1][j]*a for i,a in cert.items())<=0 for j in range(n))
    return None
def implied(r,A):
    n=len(r)
    return dual(n,[(1,(1,)+(0,)*(n-1)),(1,neg(r))]+[(0,s)for s in A]) is None
def project(g):
    T=time.monotonic();R,D,F=system(g);Rs=rows(g)
    n=15+len(F)
    for r in Rs:assert implied(r+(0,)*len(F),R)
    print(g,'necessity',len(Rs),'without domain assumptions',flush=True)
    if "--normal" in sys.argv:
        R,D,F=system(g,normal=True)
        print(g,"proving stronger sufficiency with L<=1 on every edge",flush=True)
    total=0
    while True:
        candidates=sorted({prime(r)for r in R if min(r)<0},key=lambda r:(sum(map(abs,r)),r[::-1]))
        total+=len(candidates)
        A=sorted(D)+[r+(0,)*(n-15)for r in Rs]
        kept=[]
        for r in candidates:
            if r in A:continue
            if not implied(r,A+kept):kept.append(r)
        print(g,'dimension',n,'candidates',len(candidates),'kept',len(kept),'seconds',round(time.monotonic()-T,2),flush=True)
        if n==15:
            assert not kept
            return
        # Eliminate a nonnegative variable with the lowest product. Choose
        # the last variable among ties to decouple from the original ordering.
        j=min(range(15,n),key=lambda j:((1+sum(r[j]>0 for r in kept))*sum(r[j]<0 for r in kept),-j))
        kept.append(tuple(int(i==j) for i in range(n)))
        def drop(r):return r[:j]+r[j+1:]
        R={drop(r)for r in kept if r[j]==0}
        for a in kept:
            if a[j]>0:
                for b in kept:
                    if b[j]<0:R.add(drop(tuple(a[j]*y-b[j]*x for x,y in zip(a,b,strict=True))))
        D={drop(r)for r in D}
        n-=1
if __name__=='__main__':
    print(platform.system(),platform.machine(),platform.python_version(),'nice',os.nice(0) if hasattr(os,'nice') else 'unavailable',flush=True)
    for g in range(1,5):project(g)
    print('PASS 213 independent necessity checks and 4 reverse eliminations')
