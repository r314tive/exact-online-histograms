"""Two residual octic orbits by polynomial Bezout matrix and positivity on short intervals."""
from math import gcd,prod,comb
from functools import reduce
from itertools import zip_longest

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a
def add(*args):
    return trim(list(map(sum,zip_longest(*args,fillvalue=0))))
def mul(a,b,k=1):
    if not a or not b: return []
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                p[i+j]+=k*x*y
    return trim(p)
def roots(R):
    return reduce(mul,([-i,1] for i in R),[1])
def at(p,x):
    return sum(c*x**i for i,c in enumerate(p))
def divide(p,r):
    assert at(p,r)==0
    q=[]
    for b in p[:0:-1]:
        q.append(b+(r*q[-1] if q else 0))
    assert mul([-r,1],q[::-1])==p
    return q[::-1]
def determinant(B):
    dp={0:[1]}
    for row in B:
        out={}
        for mask,val in dp.items():
            for i,entry in enumerate(row):
                if mask>>i&1: continue
                new=mask | 1<<i
                prod=mul(entry,val,(-1)**bin(mask>>i).count('1'))
                out[new]=add(out.get(new,[]),prod)
        dp=out
    return dp[(1<<len(B))-1]
def bezout(f,g):
    # x-polynomial coefficients of polynomials in y
    n=max(len(f),len(g))-1
    f=f+[[]]*(n+1-len(f));g=g+[[]]*(n+1-len(g))
    B=[[[] for _ in range(n)] for _ in range(n)]
    for i in range(1,n+1):
        for j in range(i):
            c=add(mul(f[i],g[j]),mul(f[j],g[i],-1))
            for k in range(i-j):
                B[i-k-1][j+k]=add(B[i-k-1][j+k],c)
    assert B==list(map(list,zip(*B)))
    return determinant(B)
def construct(a,b,c,case):
    Px=roots(range(7))
    # a P(y)(8-x-y) - b P(x)y
    f=[add(mul([8,-1],[a*u]),[-a*v]) for u,v in zip(Px+[0],[0]+Px)]
    f[1]=add(f[1],mul(Px,[-b]))
    # a P(z)L - c P(x)y, z=8-x-y, L=z-7 or x
    g=[[a]] if case==0 else [[0,a]]
    for i in range(8-case):
        g=[add(mul([8-i,-1],u),mul([-1],v)) for u,v in zip(g+[[]],[[]]+g)]
    g[1]=add(g[1],mul(Px,[-c]))
    for x in range(10,20):
        for y in range(9,18):
            z=8-x-y
            assert at([at(p,x) for p in f],y)==a*at(Px,y)*z-b*y*at(Px,x)
            assert at([at(p,x) for p in g],y)==a*at(Px,z)*(x if case else z-7)-c*y*at(Px,x)
    return bezout(f,g)
def homogeneous(p,A,B):
    # (1+t)^n p((A+Bt)/(1+t)) in increasing powers of t
    row=[]
    for j,c in enumerate(reversed(p)):
        row=add(mul([A,B],row),[c*comb(j,k) for k in range(j+1)])
    return row
def certify(p,steps):
    n=len(p)-1
    k=[v*steps**(n-i) for i,v in enumerate(p)]
    for j in range(-steps,10*steps):
        c=homogeneous(k,j,j+1)
        if len(c)!=n+1 or not (min(c)>0 or max(c)<0):
            return False,j
    return True,None
assert __debug__
for case,tgt in enumerate(((10,-1,-3),(12,-1,14))):
    p=construct(*tgt,case)
    print('case',case,'direction',tgt,'degree',len(p)-1)
    assert len(p)==65
    multiplicity=[]
    for i in range(9):
        j=0
        while not at(p,i):
            p=divide(p,i)
            j+=1
        multiplicity.append(j)
    print('multiplicities',multiplicity)
    assert len(p)==21
    p=[x//gcd(*p) for x in p]
    print('residual',p)
    for steps in (1,2,4,8,16,32,64,128):
        ok,j=certify(p,steps)
        print('mesh 1/'+str(steps),ok,j)
        if ok:break
    assert ok
