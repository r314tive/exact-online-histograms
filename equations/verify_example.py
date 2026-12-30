"""Independent exact checks on an exported example.

A rank over a prime field gives a lower bound over Q. Equality at the
last tested degree is also a certificate excluding additional projective
zeros and singularities there. The sign and path arguments are in the paper.
"""
from fractions import Fraction as Q
from math import gcd,isqrt,comb,prod
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
import json,re,sys

if not __debug__:raise SystemExit("use Python with assertions enabled")

def unique(pairs):
    out=dict(pairs)
    assert len(out)==len(pairs)
    return out

def decode(s):
    return json.loads(s,object_pairs_hook=unique)

def vector(v):
    assert isinstance(v,list)
    assert all(type(x)==str and str(Q(x))==x for x in v)
    return tuple(map(Q,v))

def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

def expected(n,d,tag,p):
    """Use a separate list of vertices or index tuples in the affine chart."""
    if (n,d)==(4,2):
        assert tag=='pentagon' and p is None
        a=10**9
        pts=set()
        for row in ((36*a,-24*a,80,-39,-270),(48*a,-36*a,135,-60,-320)):
            for i in range(5):
                pts.add(tuple(Q(row[(j-i)%5],sum(row)) for j in range(4)))
        return 31,-6,pts
    if d==2:
        assert tag=='five-cycle' and p is None
        out=set()
        for k in (1,2,3):
            for ix in combinations(range(n),k):
                pt=tuple(int(j in ix) for j in range(n))
                if (k-1)*(k-2)==sum(pt[i]*pt[(i+1)%5] for i in range(5)):
                    out.add(pt)
        return n+4,-1,out
    if n==d==3:
        assert tag in ('cyclic-1','cyclic-2') and p is None
        alpha=int(tag[-1])
        out={(0,0,0)}
        for w in (-1,alpha):
            for x in ((w,0,0),(w,-1,0),(alpha,-1,-1)):
                for i in range(3):out.add(x[i:]+x[:i])
        return 16,-3,out
    if n==2 and d==4 and tag=='cartesian-quartic':
        assert p is None
        a=Q(2047,4096)
        return 7,-1,set(product((0,1,2,a),repeat=2))-{(0,0),(0,1),(1,0),(a,a)}
    if n==2 and d==4:
        assert tag=='planar-quartic' and p is None
        out=set(product(range(3),repeat=2))-{(0,0)}
        out.update((Q(8,5),Q(u,v)) for u,v in ((-1,5),(5,7),(6,11),(51,25)))
        return 60,-15,out
    if n==2 and d==5 and tag!='two-type-quintic':
        assert tag=='planar-quintic' and p is None
        out=set(product((-4,0,1,3,4),(-5,-4,-1,0,1)))
        for x,y in zip((0,1,4,4,0,1,3),(-4,-4,0,1,-5,-5,-1)):out.remove((x,y))
        return 100,-25,out
    assert (tag=='ordered-grid' or d==5 and tag=='two-type-quintic') and type(p)==int
    assert p>max(100*d*d,n*(d-1)) and prime(p)
    def coord(i,j):
        if d==3:row=(0,2,-9) if i<4 else (0,5,9)
        elif d==4:row=(0,5,3,-5)
        elif tag=='two-type-quintic':row=(0,13,14,20,25) if i==0 else (0,27,26,20,15)
        else:row=tuple(-k*p for k in range(d-2))+(5,3)
        return row[j]-Q(j,p)
    def rec(pref,room):
        if len(pref)==n:
            if room<d: yield tuple(coord(i,j) for i,j in enumerate(pref))
            return
        for j in range(min(room+1,d)):
            yield from rec(pref+[j],room-j)
    out=set(rec([],d))
    a=max(abs(x) for pt in out for x in pt)
    r=-(-a.numerator//a.denominator)
    return 10*n*r,-5*r,out

def decode_problem(data):
    assert type(data)==dict and set(data)=={
        'format','n','D','family','prime','chart','barycentric','polynomials'}
    assert type(data['format'])==int and data['format']==1
    n,d=data['n'],data['D']
    assert type(n)==type(d)==int and min(n,d)>=2 and n+d>=6
    m=comb(n+d,d)-n-1
    assert type(data['barycentric'])==list and len(data['barycentric'])==m
    probs=[vector(v) for v in data['barycentric']]
    assert all(len(q)==n+1 and min(q)>0 and sum(q)==1 for q in probs)
    assert len(set(probs))==m
    scale,shift,pts=expected(n,d,data['family'],data['prime'])
    a=data['chart']
    assert type(a)==dict and type(a.get('scale'))==type(a.get('shift'))==int
    assert a=={'scale':scale,'shift':shift,'rule':'x_i = scale*q_i + shift, i = 1,...,n'}
    nodes=[tuple(scale*b+shift for b in q[:-1]) for q in probs]
    assert set(nodes)==pts
    assert type(data['polynomials'])==list and len(data['polynomials'])==n+1
    fs=[]
    for f in data['polynomials']:
        assert type(f)==list and f
        g={}
        for c,r in f:
            assert type(c)==str and re.fullmatch(r'-?[1-9][0-9]*',c)
            assert type(r)==list and len(r)==n and all(type(i)==int and i>=0 for i in r)
            assert sum(r)<=d and tuple(r) not in g
            g[tuple(r)]=int(c)
        assert gcd(*g.values())==1
        fs.append(g)
    return n,d,nodes,fs

def monomials(n,d):
    for js in combinations_with_replacement(range(n+1),d):
        t=Counter(js)
        yield tuple(t[j] for j in range(n))

def rank(rows,p):
    basis={}
    for v in rows:
        a={j:x%p for j,x in v.items() if x%p}
        while a:
            j=max(a)
            if j not in basis:
                b=pow(a[j],-1,p)
                basis[j]={k:b*z%p for k,z in a.items()}
                break
            c=a[j]
            for k,t in basis[j].items():
                u=(a.get(k,0)-c*t)%p
                if u:a[k]=u
                elif k in a:del a[k]
    return len(basis)

def height(n,d,L):
    if L<0:return 0
    return sum((-1)**i*comb(n,i)*comb(n+L-i*d,n) for i in range(min(n,L//d)+1))

def check(data,all_products=True):
    n,d,nodes,fs=decode_problem(data)
    N=len(nodes)
    exps=list(monomials(n,d))
    assert len(exps)==len(set(exps))==N+n+1
    rows=[]
    for x in nodes:
        basis=[[v**j for j in range(d+1)] for v in x]
        ev={t:prod(B[j] for B,j in zip(basis,t)) for t in exps}
        for f in fs:
            assert sum(ev[t]*c for t,c in f.items())==0,'nonzero equation at a prescribed node'
        rows.append(ev)
    s=n*(d-1)
    def multiples(k):
        for h in monomials(n,k):
            for f in fs:
                yield {tuple(a+b for a,b in zip(u,h)):c for u,c in f.items()}
    for p in (1000003,1000033,1000037,1000039,1000081):
        assert prime(p)
        if any(c.denominator%p==0 for x in nodes for c in x):continue
        if rank(fs,p)!=n+1:continue
        it=({t:c.numerator*pow(c.denominator,-1,p) for t,c in row.items()} for row in rows)
        if rank(it,p)!=N:continue
        result=[]
        for L in (range(d,s) if all_products else (s-1,)):
            expected=height(n,d,L)-height(n,d,L-d)-N
            actual=comb(n+L,n)-N-rank(multiples(L-d),p)
            if actual!=expected:break
            assert (actual==0)==(L==d or L==s-1)
            result.append((L,actual))
        else:
            assert result[-1]==(s-1,0)
            return p,result
    raise AssertionError("no confirming prime in the test list")

if __name__=="__main__":
    if len(sys.argv)>2:raise SystemExit("verify_example.py [example.json] (default stdin)")
    if len(sys.argv)==2:
        with open(sys.argv[1],encoding="utf-8") as f:raw=f.read()
    else:raw=sys.stdin.read()
    obj=decode(raw)
    p,r=check(obj)
    print("PASS",obj["family"],"nodes",len(obj["barycentric"]),"degree",obj["D"],
          "rank prime",p,"(level, deficiency)",r)
