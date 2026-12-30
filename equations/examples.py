"""Coordinates and defining equations for the finite examples in the paper.

Only Python's standard library is needed. Coordinates, ranks and evaluations
use exact arithmetic. Dense kernel computation is intended for small cases.
"""
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod, isqrt, gcd, lcm, ceil
import argparse, json, sys

if not __debug__:
    raise SystemExit("use Python with assertions enabled")

def prime_after(bound):
    p=bound+1
    while any(p%k==0 for k in range(2,isqrt(p)+1)):
        p+=1
    return p

def ordered_axes(n,d,cart=False):
    p=prime_after(max(100*d*d,n*(d-1)))
    e=Q(1,p)
    if d==5 and cart:
        X=(0,13,14,20,25)
        Y=(0,27,26,20,15)
        roots=[tuple(z-j*e for j,z in enumerate(R)) for R in [X]+[Y]*(n-1)]
    elif d>=5 and (d>5 or n>2):
        r=tuple(-j*(p+e) for j in range(d-2))+(5-(d-2)*e,3-(d-1)*e)
        roots=[r]*n
    elif d==4 and n>=3:
        roots=[(0,5-e,3-2*e,-5-3*e)]*n
    elif d==3 and n>=4:
        roots=[(0,2-e,-9-2*e)]*4+[(0,5-e,9-2*e)]*(n-4)
    else:
        raise ValueError("this case has its own construction")
    a=tuple(tuple(map(Q,row)) for row in roots)
    assert all(len(set(row))==d and row[0]==0 for row in a)
    return p,a

def indices(n,d):
    # Enumerate exactly the retained indices, without visiting the whole grid.
    for total in range(1,d+1):
        for js in combinations_with_replacement(range(n),total):
            if total==d and js[0]==js[-1]:
                continue
            counts=[0]*n
            for j in js: counts[j]+=1
            yield tuple(counts)

def pentagon():
    a=10**9
    for i in range(5):
        for row in ((36*a,-24*a,80,-39,-270),(48*a,-36*a,135,-60,-320)):
            w=row[-i:]+row[:-i]
            yield tuple(Q(x,sum(w)) for x in w[:-1])

def boolean_nodes(n):
    def vec(indices):
        return tuple(int(i in indices) for i in range(n))
    for j in range(n):yield vec([j])
    for i,j in combinations(range(n),2):
        if j<5 and j-i in (1,4):continue
        yield vec([i,j])
    for j in range(5):yield vec([j,(j+1)%5,(j+2)%5])

def cyclic_value(x,y,z,alpha):
    return x*y*(1+y)+y*z*(1+z)+z*x*(1+x)+(1+alpha)*x*y*z

def build(n,d,signed=False,cart=False):
    if min(n,d)<2 or n+d<6:
        raise ValueError("need n,D >= 2 and n+D >= 6")
    if signed and (n,d)!=(3,3):
        raise ValueError("--signed is specific to the 16-node example")
    if cart and not ((n,d)==(2,4) or d==5):
        raise ValueError("--grid-variant needs n=2,D=4 or arbitrary n>=2,D=5")
    p=None
    if (n,d)==(4,2):
        tag="pentagon"
        nodes=list(pentagon())
        scale,shift=31,-6
    elif d==2:
        tag="five-cycle"
        nodes=list(boolean_nodes(n))
        scale,shift=n+4,-1
    elif (n,d)==(3,3):
        alpha=1 if signed else 2
        tag="cyclic-"+str(alpha)
        nodes=[v for v in product((-1,0,alpha),repeat=3) if not cyclic_value(*v,alpha)]
        scale,shift=16,-3
    elif (n,d)==(2,4) and cart:
        tag="cartesian-quartic"
        r=(Q(2047,4096),2,1,0)
        nodes=[(r[i],r[j]) for i,j in indices(2,4)]
        scale,shift=7,-1
    elif (n,d)==(2,4):
        tag="planar-quartic"
        nodes=[v for v in product(range(3),repeat=2) if v!=(0,0)]
        nodes.extend((Q(8,5),y) for y in (Q(-1,5),Q(5,7),Q(6,11),Q(51,25)))
        scale,shift=60,-15
    elif (n,d)==(2,5) and not cart:
        tag="planar-quintic"
        omitted={(0,-4),(1,-4),(4,0),(4,1),(0,-5),(1,-5),(3,-1)}
        nodes=[v for v in product((-4,0,1,3,4),(-5,-4,-1,0,1)) if v not in omitted]
        scale,shift=100,-25
    else:
        tag="two-type-quintic" if cart else "ordered-grid"
        p,rows=ordered_axes(n,d,cart)
        R=max(1,max(ceil(abs(x)) for row in rows for x in row))
        nodes=[tuple(row[j] for row,j in zip(rows,a)) for a in indices(n,d)]
        scale,shift=10*n*R,-5*R
    assert scale>0
    nodes=sorted(tuple(map(Q,v)) for v in nodes)
    assert len(set(nodes))==len(nodes)==comb(n+d,n)-n-1
    probs=[tuple((v-shift)/scale for v in row) for row in nodes]
    probs=[q+(1-sum(q),) for q in probs]
    assert all(len(q)==n+1 and min(q)>0 and sum(q)==1 for q in probs)
    return tag,p,scale,shift,nodes,probs

def exponents(n,d):
    for total in range(d+1):
        for js in combinations_with_replacement(range(n),total):
            a=[0]*n
            for j in js: a[j]+=1
            yield tuple(a)

def standardize(r):
    """Primitive integer vector, first nonzero coefficient positive."""
    den=lcm(*(x.denominator for x in r))
    v=[x.numerator*(den//x.denominator) for x in r]
    g=gcd(*v)
    if g:
        if next(x for x in v if x)<0: g=-g
        v=[x//g for x in v]
    return v

def at(x,exp):
    return [prod(z**m for z,m in zip(x,p) if m) for p in exp]

def kernel(nodes,n,d):
    exp=list(exponents(n,d))
    w=len(exp)
    assert w==comb(n+d,n)
    matrix=[standardize(at(x,exp)) for x in nodes]
    a=[row[:] for row in matrix]
    cols=[]
    for j in range(w):
        i=len(cols)
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None: continue
        a[k],a[i]=a[i],a[k]
        lead=a[i][j]
        assert lead>0
        for k in range(i+1,len(a)):
            t=a[k][j]
            if t:
                g=gcd(lead,t)
                a[k]=standardize([(lead//g)*b-(t//g)*c for b,c in zip(a[k],a[i])])
        cols.append(j)
    assert len(cols)==len(a)==w-(n+1)
    polys=[]
    for j in range(w):
        if j in cols:continue
        row=[0]*w
        row[j]=1
        for v,k in reversed(list(zip(a,cols))):
            row[k]=-sum(c*r for c,r in zip(v,row))/Q(v[k])
        p=standardize(row)
        assert p[j] and all(sum(b*c for b,c in zip(p,r))==0 for r in matrix)
        polys.append({x:c for x,c in zip(exp,p) if c})
    assert len(polys)==n+1
    return polys

def instance(n,d,signed=False,equations=True,cart=False):
    tag,p,scale,shift,nodes,probs=build(n,d,signed,cart)
    res={'format':1,'n':n,'D':d,'family':tag,'prime':p,
         'chart':{'rule':'x_i = scale*q_i + shift, i = 1,...,n','scale':scale,'shift':shift},
         'barycentric':[[str(a) for a in v] for v in probs]}
    if equations:
        polys=kernel(nodes,n,d)
        res['polynomials']=[[[str(c),list(x)] for x,c in p.items()] for p in polys]
    return res

def serialize(d):
    return json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("D",type=int)
    parser.add_argument("--signed",action="store_true",help="use the signed grid of the Lean proof at n=D=3")
    parser.add_argument("--points-only",action="store_true",help="skip dense kernel computation")
    parser.add_argument("--grid-variant",action="store_true",help="alternative grid for n=2,D=4 or n>=2,D=5")
    args=parser.parse_args()
    try:
        data=instance(args.n,args.D,args.signed,not args.points_only,args.grid_variant)
        print(serialize(data))
    except ValueError as e:
        parser.error(str(e))
