"""Exact dual prices from one-deletion inequalities. Run with CPython 3.11+."""
from fractions import Fraction as F
from collections import Counter
from math import factorial as fac,prod,comb


def simplex(c,A,rhs):
    # Bland pivots with the residual variables representing a feasible basis.
    m,n=len(rhs),len(c)
    assert m==len(A) and all(0<=r for r in rhs)
    a=[[F(v) for v in x]+[F(i==j) for j in range(m)]+[F(b)]
       for i,(x,b) in enumerate(zip(A,rhs,strict=True))]
    z=[-F(v) for v in c]+[F(0)]*(m+1)
    basis=list(range(n,n+m))
    for h in range(5000):
        k=next((j for j in range(n+m) if z[j]<0),None)
        if k is None:
            v=[F(0)]*(m+n)
            for i,j in enumerate(basis):
                v[j]=a[i][-1]
            return z[-1],v[:n],z[n:-1],h
        _,_,i=min((x[-1]/x[k],basis[q],q) for q,x in enumerate(a) if x[k]>0)
        basis[i]=k
        x=a[i]=[num/a[i][k] for num in a[i]]
        for j,y in enumerate(a+[z]):
            if j==i:
                continue
            t=y[k]
            if t:
                for p in range(n+m+1):
                    if x[p]:
                        y[p]-=t*x[p]
    raise ArithmeticError('iteration cap')


def parts(n,m,f=1):
    if m==0:
        if n==0:
            yield ()
        return
    for a in range(f,n//m+1):
        for v in parts(n-a,m-1,a):
            yield (a,)+v


def size(x):
    return fac(sum(x))*fac(len(x))//prod(map(fac,x))//prod(map(fac,Counter(x).values()))


def solve(m,n,report=False):
    base=list(parts(n-1,m))
    rows=list(parts(n,m))
    C=comb(n+1,m)
    N=m**n
    values=[prod(x)+prod(x[:-1]) for x in rows]
    weight=[size(x) for x in rows]
    def row(y):
        return [sum(tuple(sorted(y[:i]+(a+1,)+y[i+1:]))==x for i,a in enumerate(y)) for x in rows]
    extend=[row(y) for y in base]
    ids=[list(map(int,(i==j for j in range(len(rows))))) for i in range(len(rows))]
    c=[v*w for v,w in zip(values,weight,strict=True)]
    H=[a+[-x for x in a] for a in extend]
    zero=[0]*len(base)
    out={}
    for mode in ('mean','peak'):
        A=H+([a+[-t for t in a] for a in ids] if mode=='mean'
             else [weight+[0]*len(rows)])
        rhs=zero+([1]*len(rows) if mode=='mean' else [1])
        val,xx,yy,piv=simplex(c+[-v for v in c],A,rhs)
        lam=[x-y for x,y in zip(xx,xx[len(rows):])]
        target=val/(N*C if mode=='mean' else C)
        norm=sum(w*max(0,l) for l,w in zip(lam,weight))
        rem=[F(v)-sum(extend[j][i]*yy[j] for j in range(len(base)))/w
             for i,(v,w) in enumerate(zip(values,weight))]
        assert all(r>=0 for r in rem)
        assert val==sum(a*b for a,b in zip(lam,c))
        assert all(sum(a*b for a,b in zip(lam,s))<=0 for s in extend)
        if mode=='mean':
            assert max(lam)<=1 and val==sum(r*w for r,w in zip(rem,weight))
        else:
            assert norm<=1 and max(rem)==val and (val==0 or norm==1)
        print(m,n,mode,'rows',len(rows),'pivots',piv,'price',target,float(target),'point',val/norm/C if norm else F(0))
        out[mode]=dict(zip(rows,lam))
        if report:
            print('price,density',val,norm)
            for i,x in enumerate(rows):
                print(' '.join(map(str,x)),values[i],weight[i],lam[i],rem[i])
            print('basis',list(map(str,yy[:len(base)])))
    return out


if __name__=='__main__':
    for n in range(5,15):
        solve(5,n,n==14)
