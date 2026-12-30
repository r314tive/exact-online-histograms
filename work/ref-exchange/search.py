"""Small fixed-grid search for two deleted and two inserted nodes."""
from itertools import product,combinations
from fractions import Fraction as F
from math import comb,prod

def search(d,n,full=False):
    G=list(product(range(d),repeat=n))
    E=[x for x in G if sum(x)==d]
    U=[x for x in G if sum(x)==d+1]
    support=[x for x in G if sum(x)>=d]
    def P(a,x): return prod(comb(xi,ai) for ai,xi in zip(a,x))
    vals={a:{x:P(a,x) for x in support} for a in E}
    def at(a,b,x): return vals[a][x], vals[b][x]
    def nexts(x):
        for i,v in enumerate(x):
            if v<d-1: yield i,v,x[:i]+(v+1,)+x[i+1:]
    def sym(a,b):return tuple(sorted(zip(a,b)))
    seen=set()
    types={}
    for a,b in combinations(E,2):
        if sym(a,b) in seen or sym(b,a) in seen:continue
        seen.add(sym(a,b))
        for c,r in combinations(U,2):
            A,B=at(a,b,c)
            C,D=at(a,b,r)
            det=A*D-B*C
            if not det: continue
            u,v=F(D-B,det),F(A-C,det)
            if not(u*v):continue
            hv={x: comb(sum(x)-1,d)-u*vals[a][x]-v*vals[b][x] for x in support}
            if sum(h==0 for h in hv.values())!=len(E): continue
            edges=[(x,i,w,y) for x,h in hv.items() if h and sum(x)<=d+1 for i,w,y in nexts(x) if h*hv[y]<0]
            if len({s[1] for s in edges})<n: continue
            first=[e for e in edges if sum(e[0])==d]
            central=[e for e in first if e[2]==1 or d==3]
            ce=len({e[1] for e in central})
            fe=len({e[1] for e in first})
            typ=(ce,fe)
            if typ not in types:types[typ]=0
            types[typ]+=1
            if full or types[typ]<=2:print(d,n,typ,(a,b),(u,v),(c,r),edges)
    print('types',types)
if __name__=='__main__':
    search(4,3)
    search(3,3)
    search(3,4)
