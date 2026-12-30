"""Exact projection to simplex-pair coordinates by Fourier-Motzkin. One unit = 1/4."""
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
from functools import lru_cache
from math import gcd
from fractions import Fraction as Q
import sys
if not __debug__:raise SystemExit('enable assertions')
I=(1,2,3,4)
class L(tuple):
    def __add__(s,t):return L(a+b for a,b in zip(s,t))
    def __sub__(s,t):return L(a-b for a,b in zip(s,t))
    def __neg__(s):return L(-v for v in s)
    def __mul__(s,t):return L(v*t for v in s)
    def __rmul__(s,t):return s*t
    def prim(s):
        g=gcd(*s)
        return s if g<2 else L(t//g for t in s)
    def drop(s,k):return L(s[:k]+s[k+1:])
def E(k,d):return L(int(j==k) for j in range(d))
def scalar(s):
    return s[0]+4*min(0,*s[1:4])+4*min(0,*s[4:7])
def eval16(s):
    return tuple(s[0]+4*((s[i] if i else 0)+(s[j]if j else 0))for i in [0,1,2,3]for j in [0,4,5,6])
def clean(rows):
    by=defaultdict(list)
    for s in sorted(set(r.prim() for r in rows)):
        if not any(s[7:]) and scalar(s)>=0:continue
        g=gcd(*s[7:]) or 1
        gkey=tuple(x//g for x in s[7:]);grp=by[gkey]
        z=eval16(s)
        if any(all(v*b<=a*w for v,w in zip(x,z))for r,x,a in grp for b in [g]):continue
        grp[:]=[(r,x,a) for r,x,a in grp if not all(v*g>=a*w for v,w in zip(x,z))]
        grp.append((s,z,g))
    return {r for grp in by.values()for r,x,a in grp}
def fm(rows,k):
    lo=[];hi=[];nil=[]
    for r in rows:
        a=r[k]
        if a<0:hi.append((-a,r.drop(k)))
        elif a>0:lo.append((a,r.drop(k)))
        else:nil.append(r.drop(k))
    return clean(nil+[b*u+a*v for a,u in lo for b,v in hi])
def symbolic(G):
    # Coordinates: (1, p123, p'123, t12,t13,t12',t13', root4/shifts).
    d=13;C=E(0,d);core=set();sub=set()
    P=[{j:E(j+3*h,d) for j in I[:-1]} for h in range(2)]
    for p in P:p[4]=4*C-p[1]-p[2]-p[3]
    S=[]
    for h in range(2):
        pairs=[E(7+2*h,d),E(8+2*h,d)]
        pairs.append(-pairs[0]-pairs[1])
        S.append({(i,j):pairs[((i-1)^(j-1))-1] for i,j in permutations(I,2)})
    Y=[{},{}]
    for i,j in combinations(I,2):
        xs=[P[h][i]+P[h][j]+S[h][i,j] for h in range(2)]
        if {i,j}&G:core.update([3*C+xs[0]-xs[1],3*C-xs[0]+xs[1]])
        for x in xs:core.update([x,4*C-x])
    for c in I:
        i,j,k=sorted(set(I)-{c})
        loc=set()
        for h in range(2):
            p=P[h];s=S[h];U={i:E(11+h,d)}
            U[j]=U[i]+s[i,j]
            U[k]=U[j]+s[j,k]
            assert U[k]+s[k,i]==U[i]
            for a,b in [(i,j),(j,k),(k,i)]:
                Y[h][a,b]=p[b]+U[b]
                Y[h][b,a]=p[a]-U[a]
            loc.update(Y[h][a,b]for a,b in permutations((i,j,k),2))
        for a,b in permutations((i,j,k),2):
            if a in G:
                z=Y[0][a,b]-Y[1][a,b]
                loc.update([3*C+z,3*C-z])
        sub.update(fm(fm(loc,12),11))
    return clean([*sub,*(L(v[:11])for v in core)])
def project(G,verbose=True,prune=None):
    rows=symbolic(G)
    if prune:rows=prune(rows)
    if verbose:print('input',G,len(rows),flush=True)
    for k in range(4):
        d=len(next(iter(rows)))
        js=range(7,d)
        score=lambda i: sum(s[i]>0 for s in rows)*sum(s[i]<0 for s in rows)
        j=min(js,key=score)
        if verbose:print('pending',d,j,score(j),flush=True)
        if score(j)>150000:raise ValueError('limit')
        rows=fm(rows,j)
        if prune:rows=prune(rows)
        if verbose:print('stage',k,len(rows),flush=True)
    return rows
if __name__=='__main__':
    from pathlib import Path
    import runpy
    runpy.run_path(str(Path(__file__).with_name('certificate.py')), run_name='__main__')
