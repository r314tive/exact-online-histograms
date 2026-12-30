"""Finite exact cross-checks. The all-direction arguments are in REVIEW.md."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, prod
import platform, sys

def choose(x,k):
    return prod(x-r for r in range(k))/F(factorial(k))

def unit(n,*items):
    return tuple(items)+(0,)*(n-len(items))

def inc(x,i):
    return tuple(v+(k==i) for k,v in enumerate(x))

def terms(n,d,table=False):
    if d==2:
        plus=[tuple(int((k-i)%5<3 and k<5) for k in range(n)) for i in range(5)]
        pairs=[tuple(int((k-i)%5<2 and k<5) for k in range(n)) for i in range(5)]
        return dict.fromkeys(pairs,F(1,2)),plus
    if d==3:
        pairs=[(0,1),(1,2),(2,0)] if n==3 or table else [(0,1),(2,3)]
        minus=[tuple((k==i)*2+(k==j) for k in range(n)) for i,j in pairs]
        return dict.fromkeys(minus,F(1,2)),[inc(a,j) for a,(_,j) in zip(minus,pairs)]
    if (n,d)==(3,4):
        if table:
            minus=[(0,1,3),(0,3,1),(1,1,2),(1,2,1)]
            return dict(zip(minus,[F(1,2)]*2+[F(1,6)]*2)),[(0,2,3),(0,3,2),(1,1,3),(1,3,1)]
        return {(2,1,1):F(1,3),(0,1,3):F(1,2)},[(3,1,1),(0,2,3)]
    k=d-2
    a=unit(n,k,1,1)
    b=unit(n,1,k,1) if k>=3 else unit(n,1,k,0,1)
    return {a:F(1,k+1),b:F(1,k+1)},[inc(a,0),inc(b,1)]

def powers(n,d):
    if n==1:
        yield from ((j,) for j in range(d+1))
    else:
        for i in range(d+1):
            for x in powers(n-1,d-i):
                yield (i,)+x

def rank(A,p=65537):
    r=0
    for j in range(len(A[0])):
        t=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if t is None:continue
        A[r],A[t]=A[t],A[r]
        pivot=A[r]
        f=pow(pivot[j],-1,p)
        for i in range(r+1,len(A)):
            if (v:=A[i][j]%p):
                w=(v*f)%p
                A[i]=[(a-w*b)%p for a,b in zip(A[i],pivot)]
        r+=1
        if r==len(A):break
    return r

def exact_grid(n,d,table=False):
    pieces,plus=terms(n,d,table)
    # Integer scale d! includes every listed denominator.
    scale=factorial(d)
    terms0=[(int(c*scale),[(j,r) for j,r in enumerate(a) if r]) for a,c in pieces.items()]
    hits=[]
    def basis(x,t):
        return prod(comb(x[j],r) for j,r in t)
    for x in product(range(d),repeat=n):
        s=sum(x)
        val=scale*(comb(s-1,d) if s else (-1)**d)-sum(c*basis(x,t) for c,t in terms0)
        expect=(1<=s<=d and x not in pieces) or x in plus
        assert (val==0)==expect,(n,d,x,val,expect)
        if expect: hits.append(x)
    assert len(hits)==comb(n+d,n)-n-1
    assert rank([[basis(x,t) for _,t in terms0] for x in plus])==len(plus)
    small=len(hits)<155
    if small:
        mons=list(powers(n,d))
        assert rank([[prod(v**i for v,i in zip(x,p)) for p in mons] for x in hits])==len(hits)
    return d**n,len(hits),small

def grid_checks():
    cases=[(n,2,False) for n in range(5,11)]
    cases+=[(n,3,False) for n in range(3,9)]
    cases+=[(n,3,True) for n in range(4,8)]
    cases+=[(3,4,True)]
    for n,dmax in [(3,24),(4,12),(5,8),(6,6),(7,5)]:
        cases+=[(n,d,False) for d in range(4,dmax+1)]
    vals=[exact_grid(*c) for c in cases]
    print('grid cases count, grid points, marked points, full monomial ranks',len(vals),*map(sum,zip(*vals)))
    for n in range(3,11):
        print('n',n,'degrees with two/three exchanges or Boolean case',[d for nn,d,t in cases if n==nn and not t],'reference variants',[d for nn,d,t in cases if n==nn and t])

def lower(n,d):
    m=n+1
    mixed=[x for x in powers(m,d) if sum(x)==d and max(x)<d]
    mset=set(mixed)
    omitted=0
    def additional(r,M,x):
        nonlocal omitted
        assert sum(x)==d and min(x)==-1 and max(x[r:])<d and min(x[r:])>=0
        assert all(any(0<=xi<ai for xi,ai in zip(x,a)) for a in M)
        omitted+=1
    def distribute(x,start):
        rest=d+1
        for i in range(start,len(x)):
            if x[i]==-1:continue
            x[i]=min(d-1,rest)
            rest-=x[i]
        assert rest==0
    for a in mixed:
        if not a[0]:continue
        x=[0]*m
        x[0]=-1
        j=next(i for i in range(1,m) if a[i])
        rest=d+1
        for i in range(1,m):
            if i==j:continue
            x[i]=min(d-1,rest)
            rest-=x[i]
        additional(1,[a],x)
    def edge(i,j,t):
        a=tuple(t*(k==i)+(d-t)*(k==j) for k in range(m))
        assert a in mset
        return a
    for t in range(1,d):
        a=edge(0,1,t)
        for b in mixed:
            if b==a or not any(b[:2]):continue
            x=[0]*m
            x[int(bool(b[0]))]=-1
            distribute(x,2)
            additional(2,[a,b],x)
    miss=0
    for t,u,v in product(range(1,d),repeat=3):
        M=[edge(0,1,t),edge(1,2,u),edge(2,0,v)]
        x=[-1,0,0]+[0]*(n-2)
        if d==2:
            miss+=1
            continue
        if n>=4:distribute(x,3)
        else:
            ss=[sum(d-a[i] for a in M if a[i]) for i in range(3)]
            if max(ss)<4:
                assert d==3 and t==u==v
                miss+=1
                continue
            i=ss.index(max(ss))
            x=[0,0,0,d-1]
            x[i]=-1
            rest=2
            for a in M:
                if not a[i]:continue
                j=next(k for k in range(3) if k!=i and a[k])
                x[j]=min(rest,a[j]-1)
                rest-=x[j]
        additional(3,M,x)
    return omitted,miss

def lower_checks():
    vals=[lower(n,d) for n,dmax in [(3,8),(4,6),(5,5),(6,4)] for d in range(2,dmax+1) if n+d>=6 and (n,d)!=(4,2)]
    print('representative lower tests, extra-zero checks, designated missed-line triangles',len(vals),*map(sum,zip(*vals)))

def pivot():
    counts=[0,0,0]
    for x,y,z in product(range(-18,19),repeat=3):
        if not(x or y or z):continue
        if max(abs(y),abs(z))>=abs(x):
            route=0
        elif x*y>=0 or 16*abs(y)<=9*abs(x):
            route=1
        else:route=2
        if route==1:
            assert abs(z)<=abs(x) and 16*abs(y)<=(16 if y*x>=0 else 9)*abs(x)
        else:
            m,u=max(((a,b) for a,b in [(y,z),(z,y)] if route==0 or a*x<0),key=lambda p:abs(p[0]))
            assert m and 9*abs(x)<=(9 if m*x>=0 else 16)*abs(m)
            assert 9*abs(u)<=(9 if m*u>=0 else 16)*abs(m)
        counts[route]+=1
    print('quartic pivot cases by route',counts)

def margins():
    def g(x,d):
        return prod(x-r for r in range(d))
    assert abs(g(F(3,40),5))>F(3,2) and abs(g(3+F(2,9),5))>F(3,2)
    assert abs(g(F(5,4),6))==F(17325,4096)
    assert abs(g(F(3,2),6))==F(315,64)
    assert abs(g(F(5,2),6))==F(225,64)
    old6=F(25,6)-(F(229,64)+F(8,45)+F(31,7680)+F(16,60)*F(31,60)*F(11,4))
    old5=F(19,5)-(F(3,2)*choose(2+F(11,20),2)+choose(2-F(11,20),2)+2*F(3,8)*F(3,40)*F(18,5)+2*F(2,5)*F(43,80)*F(3,40)+F(3,8)*F(43,80)*F(25,19))
    w=F(1,2)
    old4=3*(choose(4+w,4)-F(1,16))-(1+(1+w)**3*(1+w/2)+F(7,2)*w)
    new3=F(35,16)-F(1,10)-(1+choose(F(13,6),2)*F(8,5))/2-F(6,25)-F(13,48)
    new4=(1+3*w/2)*(2-5*w/2)-F(5,4)
    assert min(old4,old5,old6,new3,new4)>0
    print('old quartic, quintic, D>=6 and new cubic, D>=4 margins',*(str(z) for z in [old4,old5,old6,new3,new4]))

if __name__=='__main__':
    print(platform.system(),platform.machine(),sys.version.split()[0])
    margins()
    pivot()
    lower_checks()
    grid_checks()
    print('PASS')
