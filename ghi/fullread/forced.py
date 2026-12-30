"""Independent exact LPs after the five forced reads, with primal and dual witnesses.

The main calculation uses only stdlib Fraction. It creates no files. The
deletion prices are certificates. Their source is irrelevant to the signed
inequality used by Lean.
"""
from pathlib import Path
import runpy
from collections import Counter
from fractions import Fraction as F
from math import comb,prod,factorial as fac

source=runpy.run_path(str(Path(__file__).with_name('prices.py')))
simplex,parts,size=[source[k] for k in ('simplex','parts','size')]
C=comb(15,5)
M=5**9
classes=tuple(parts(5,5,0))


def add(x,i):
    return x[:i]+(x[i]+1,)+x[i+1:]


def sub(x,i):
    return x[:i]+(x[i]-1,)+x[i+1:]


def order(f,x):
    return tuple(t for _,t in sorted(zip(f,x,strict=True)))


def words(f,x):
    z=fac(sum(x)-sum(f))//prod(fac(a-b) for a,b in zip(x,f,strict=True))
    mult=prod(fac(b) for b in Counter(f).values())//prod(fac(b) for b in Counter(zip(f,x)).values())
    return z*mult


def layers(f):
    batch=[{f}]
    for _ in range(9):
        batch.append({order(f,add(x,i)) for x in batch[-1] for i in range(5)})
    return [sorted(l) for l in batch]


def rhs(x):
    return prod(x)+prod(x)//max(x)


def matrix(f,rows,cols):
    def row(x):
        coeff=Counter()
        for i,k in enumerate(x):
            if k>f[i]:
                coeff[order(f,sub(x,i))]+=k-f[i]
        return [coeff[y] for y in cols]
    return [row(x) for x in rows]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True) if x and y)


def optimize(f):
    lev=layers(f)
    rows=[x for x in lev[-1] if all(x)]
    cols=[x for x in lev[-2] if all(x)]
    W=[words(f,x) for x in rows]
    V=[words(f,y) for y in cols]
    weights=[45*v for v in V]
    h=list(map(rhs,rows))
    D=matrix(f,rows,cols)
    T=max(h)
    assert sum(words(f,x) for x in lev[-1])==M
    assert [dot(W,z) for z in zip(*D)]==weights
    ans={}
    for mode in ('mean','peak'):
        r=len(rows)
        if mode=='mean':
            opt,v,dual,piv=simplex(weights,D,h)
            n=dot(h,W)-opt
            prices=[1-a/w for a,w in zip(dual,W,strict=True)]
            score=F(n,M*C)
            assert max(prices)<=1
        else:
            c=[0]*len(cols)+[1]
            A=[row+[0] for row in D]+[[-s for s in row]+[1] for row in D]
            opt,v,dual,piv=simplex(c,A,h+[T-a for a in h])
            v=v[:-1]
            n=T-opt
            prices=[(dual[r+i]-dual[i])/W[i] for i in range(r)]
            norm=dot(W,[max(a,0) for a in prices])
            assert norm==1 and n>0
            score=n/C
        rec={y:z for y,z in zip(cols,v,strict=True)}
        lam={x:F(z) for x,z in zip(rows,prices,strict=True)}
        assert min(v)>=0 and dot(prices,[b*w for b,w in zip(h,W)])==n
        losses=[b-dot(row,v) for b,row in zip(h,D,strict=True)]
        assert min(losses)>=0
        assert (dot(W,losses) if mode=='mean' else max(losses))==n
        for y in lev[-2]:
            assert sum(lam.get(order(f,add(y,i)),F(-4)) for i in range(5))<=0
        ans[mode]=score,lam,rec,piv
    return ans


def full():
    total,best=F(0),F(0)
    for f in classes:
        results=optimize(f)
        a,b=[results[key][0] for key in ('mean','peak')]
        total+=a*size(f)/5**5
        best=max(best,b)
        print(''.join(map(str,f)),size(f),[len(results[k][1]) for k in results],
              [results[k][3] for k in results],a,b,flush=True)
    print('primal and dual values agree')
    print('mean',total,float(total),'peak',best,float(best))
    assert total==F(9336101934552,68741768798828125)
    assert best==F(2994520,2654090439)


if __name__=='__main__':
    full()
