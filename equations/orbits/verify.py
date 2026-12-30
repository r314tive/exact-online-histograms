"""Independent integer/rational certificates for all one-point deletions.
No use of the search's evaluation or resultant routines.
"""
if not __debug__: raise SystemExit('enable assertions')
import platform
import sys
from itertools import product, permutations, combinations
from math import comb, gcd, lcm
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
assert __debug__
def g(x): return x**3-x
def h(x,y,z): return x*y*(y+1)+y*z*(z+1)+z*x*(x+1)+2*x*y*z
# p, first coordinate (0=x, 1=y, 2=z), extra L, a,b,A,c,d,B.
data = [
    ('--0',1,lambda x,y,z: x*y*(x+y)-y*z*(z+1),           (-1,-1,1,-1,1,1)),
    ('--+',2,lambda x,y,z: y*z*(z+1),                       (-1, 1,1,-1,2,1)),
    ('-00',1,lambda x,y,z: x*(x-1)*(1+y)-2*y*z*(z+1)+2*x*z*(z-y),
                                                             ( 2,-1,2, 0,1,1)),
    ('-0+',2,lambda x,y,z: (x-y)*z*(z+1),                   (-2,-1,2,-1,-1,1)),
    ('000',0,lambda x,y,z: x*x+y*y+z*z-1+x*x*y+y*y*z+z*z*x-x*y*z,
                                                             ( 1, 1,1, 0,1,1)),
    ('00+',0,lambda x,y,z: (x+1)*z*(z+1),                   (-1,-2,1, 1,1,2)),
]
def text(p):return ''.join('-0+'[x+1]for x in p)
def xyz(u,v,w,j):
    p=(u,v,w)
    return p[-j:]+p[:-j]
T=(-1,0,1)
grid=set(product(T,repeat=3))
S={p for p in grid if not h(*p)}
assert len(S)==16
def zero_strip(v):
    while v and v[-1]==0:v.pop()
    return v
def primitive(v):
    if not v:return []
    mult=lcm(*(c.denominator for c in v))
    v=[int(c*mult)for c in v]
    d=gcd(*v)
    if v[-1]<0:d=-d
    return [c//d for c in v]
def peval(f,u):
    return sum(c*u**i for i,c in enumerate(f))
def pgcd(f,w):
    f=zero_strip(f[:])
    w=zero_strip(w[:])
    while w:
        while len(f)>=len(w):
            a=Q(f[-1],w[-1])
            for i,c in enumerate(reversed(w),1):
                f[-i]-=a*c
            zero_strip(f)
        f,w=w,f
    return primitive(f)
def strike(f,x):
    k=0
    while f and peval(f,x)==0:
        q=[f[-1]]
        for c in f[-2:0:-1]:
            q.append(c+x*q[-1])
        assert f[0]==-x*q[-1]
        f=q[::-1]
        k+=1
    return f,k
def posit(f):
    # Tails ±(2+t) and bounded intervals v=(a+b*t)/(1+t).
    assert f and f[-1]>0 and len(f)%2
    deg=len(f)-1
    for s in (-1,1):
        cs=[sum(c*comb(i,j)*2**(i-j)*s**i for i,c in enumerate(f) if i>=j)
            for j in range(len(f))]
        assert cs[0]>0 and min(cs)>=0, (f,s,cs)
    pts=[-2,-1,Q(-1,2),0,1,2]
    for a,b in zip(pts,pts[1:]):
        cs=[0]*len(f)
        for i,c in enumerate(f):
            for j in range(i+1):
                for k in range(deg-i+1):
                    cs[j+k]+=c*comb(i,j)*a**(i-j)*b**j*comb(deg-i,k)
        assert cs[0]>0 and cs[-1]>0 and min(cs)>=0,(f,a,b,cs)
def pmul(f,g):
    if not f or not g:return []
    out=[0]*(len(f)+len(g)-1)
    for i,c in enumerate(f):
        for j,d in enumerate(g):
            out[i+j]+=c*d
    return zero_strip(out)
def sylvester(F,G):
    # Rows F, wF, w²F, G, wG in ascending powers of w.
    rows=[([[]]*i+func+[[]]*4)[:5]for func in (F,G)for i in range(6-len(func))]
    d=[0]*16
    for p in permutations(range(5)):
        s=(-1)**sum(p[i]>p[j]for i,j in combinations(range(5),2))
        term=[s]
        for i,j in enumerate(p):term=pmul(term,rows[i][j])
        for i,c in enumerate(term):d[i]+=c
    return primitive(zero_strip(d))
def build(fun,deg):
    # Cubic coefficient extraction by centered differences at -1,0,1,2.
    def uni(l):
        u,v,w,t=l
        c=Q(w+u,2)-v
        b=Q(w-u,2)
        d=Q(t-v-2*b-4*c,6)
        return [v,b-d,c,d]
    grid=[uni([fun(v,w) for v in (-1,0,1,2)])for w in (-1,0,1,2)]
    coef=list(zip(*(uni(row)for row in zip(*grid))))
    assert all(c.denominator==1 and (not c or (i+j<=3 and i<=deg))
               for i,row in enumerate(coef)for j,c in enumerate(row))
    return [zero_strip(list(map(int,row))) for row in coef[:deg+1]]
def rankmod(R,p=101):
    R=[[int(v)%p for v in row] for row in R]
    r=0
    for j in range(len(R[0])):
        i=next((k for k in range(r,len(R))if R[k][j]),None)
        if i is None:continue
        R[i],R[r]=R[r],R[i]
        t=pow(R[r][j],-1,p)
        for k in range(r+1,len(R)):
            scale=t*R[k][j]
            R[k]=[(x-y*scale)%p for x,y in zip(R[k],R[r])]
        r+=1
    return r
def dd(f,p,j):
    def val(t):
        q=list(p);q[j]+=t
        return f(*q)
    c=Q(val(-2)-8*val(-1)+8*val(1)-val(2),12)
    assert c.denominator==1
    return int(c)
def rank_tests(L,Y):
    cubics=[lambda x,y,z:g(x),lambda x,y,z:g(y),lambda x,y,z:g(z),h,L]
    assert all(not f(*p) for f in cubics for p in Y)
    E=[[x**a*y**b*z**c for a,b,c in product(range(4),repeat=3) if a+b+c<=3]
       for x,y,z in sorted(Y)]
    assert rankmod(E)==15
    J=[]
    for p in sorted(Y):
        dr=[[dd(f,p,i)for f in cubics]for i in range(3)]
        for u,v in combinations(dr,2):
            J.append([u[i]*v[j]-v[i]*u[j] for i,j in combinations(range(5),2)])
    assert rankmod(J)==10
    return rankmod(E),rankmod(J)
def verify(label,j,L,pars):
    a,b,A,c,d,B=pars
    Y={p for p in S if text(p)!=label}
    assert len(Y)==15
    print(label,'uvw','xyz'[j:]+'xyz'[:j],pars,'ranks mod 101',rank_tests(L,Y))
    for u in T:
        def F(v,w):
            p=xyz(u,v,w,j)
            return A*g(v)+a*h(*p)+b*L(*p)
        def G(v,w):
            p=xyz(u,v,w,j)
            return B*g(w)+c*h(*p)+d*L(*p)
        f=build(F,2);r=build(G,3)
        assert r[3]==[B]
        D=sylvester(f,r)
        assert D
        m=[]
        for v in T:
            D,k=strike(D,v)
            m.append(k)
        posit(D)
        print('  u',u,'powers',m,'positive remainder',D)
        for v in T:
            h0=pgcd([peval(row,v)for row in f],[peval(row,v)for row in r])
            for w in T:
                h0,k=strike(h0,w)
                assert bool(k)==(xyz(u,v,w,j) in Y)
            if h0!=[1]:
                assert len(h0)==3 and h0[1]**2 < 4*h0[2]*h0[0]
                print('    v',v,'gcd remainder',h0)
    return next(p for p in S if text(p)==label)
if __name__=='__main__':
    print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0])
    for name in ['verify.py']:
        print(name,sha256(Path(__file__).with_name(name).read_bytes()).hexdigest())
    reps=[verify(*tr)for tr in data]
    assert S=={p[j:]+p[:j]for p in reps for j in range(3)}
    print('PASS 6 cyclic classes, 16 deletions, 18 Sylvester determinants, 54 univariate gcds')
