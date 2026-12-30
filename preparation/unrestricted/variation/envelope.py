"""Exact price of changing responses for a nonempty finite family of profiles.

Four coordinates per parameter, stars and rooted flows as in the paper.
The decision program uses rational input, no external LP solver.
"""
from pathlib import Path
from itertools import combinations as choose, permutations, product
from fractions import Fraction as Q
import argparse, json, sys
if not __debug__:raise SystemExit('enable assertions')
I=(1,2,3,4)
E=tuple(choose(I,2))
def rest(*indices):
    return tuple(i for i in I if i not in indices)
def e(i,j):return (min(i,j),max(i,j))
def comp(f):return rest(*f)
def unit(h):return tuple(Q(int(i==h)) for i in I)
bar=(Q(1,4),)*4
def number(x):
    if type(x) not in (int,str):raise ValueError('use integer or rational string')
    return Q(x)
def vector(v):
    if not isinstance(v,list) or len(v)!=4:raise ValueError('expected a four-coordinate vector')
    v=tuple(map(number,v))
    if min(v)<0 or sum(v)!=1:raise ValueError('require nonnegative coordinates of sum one')
    return v
def profiles(raw):
    if type(raw)!=list or not raw or any(type(t)!=list or len(t)!=2 for t in raw):
        raise ValueError('expected nonempty list of [p,q] pairs')
    return [(vector(p),vector(q)) for p,q in raw]
def summary(P):
    u={i:8*min(p[i-1] for p in P) for i in I}
    w={i:8*(1-max(p[i-1] for p in P)) for i in I}
    v={f:8*min(sum(p[i-1] for i in f) for p in P) for f in E}
    assert all(v[f]>=sum(u[i] for i in f) for f in E)
    assert all(w[i]>=v[e(j,k)]+u[l] for i,j,k,l in permutations(I))
    return u,v,w

def easy(u,v,w):
    # All quantities here are scaled by eight.
    D=8-sum(u.values())
    spread={i:8-w[i]-u[i] for i in I}
    if not D:return 0,None
    if max(spread.values())<=3:
        for i in I:
            if not spread[i] and u[i]+2*D<=8:
                return 6,i
    return (8,None) if D<=6 else (None,None)

def system(u,v,w,G,frozen=()):
    """Fixed size system b+A s >= 0, s>=0; 4*x bounded by L and 4-H.

    Coordinate (i,c,j) gives a lower bound for 4*y^c_ij.
    Its value when j=c is the leftover of the unit row.
    """
    g=set(G)
    assert set(frozen)<=g<=set(I)
    keys=[('z',i,c,j) for i in sorted(g) for c in rest(i) for j in rest(i,c)]
    keys+=[(k,i,j) for k in ('L','H') for i,j in E]
    n=len(keys)
    def unit(key):
        return {keys.index(key):1}
    def add(*vs):
        d={}
        for terms in vs:
            for j,a in terms.items():
                d[j]=d.get(j,0)+a
        return {k:x for k,x in d.items() if x}
    def neg(v):
        return {j:-x for j,x in v.items()}
    def z(i,c,j):
        if i not in g or i==c:return {}
        if c!=j:return unit(('z',i,c,j))
        return add({-1:4 if i in frozen else 1},*(neg(z(i,c,k)) for k in rest(i,c)))
    L={f:unit(('L',*f)) for f in E}
    H={f:unit(('H',*f)) for f in E}
    rows=[];names=[]
    def record(label,b,*terms):
        coeff=add(*terms)
        b=Q(b)+coeff.pop(-1,0)
        if not coeff and b>=0:return
        names.append(label)
        rows.append((b,coeff))
    for c in I:
        for i in rest(c):
            record(('root',i,c),0,z(i,c,c))
            j,k=rest(c,i)
            record(('target',i,c),u[i],neg(z(j,c,i)),neg(z(k,c,i)))
            record(('cap',i,c),0,H[e(i,c)],neg(z(i,c,j)),neg(z(i,c,k)))
        for i,j in E:
            record(('edge',i,j,c),0,L[i,j],neg(z(i,c,j)),neg(z(j,c,i)))
    for f in E:
        record(('pair',*f),v[f],neg(L[f]),neg(H[comp(f)]))
        record(('box',*f),4,neg(L[f]),neg(H[f]))
    for h in I:
        star=[f for f in E if h in f]
        triangle=[f for f in E if h not in f]
        for kind,edges,bottom,top in [('star',star,4+u[h],w[h]),('triangle',triangle,w[h],4+u[h])]:
            record((kind,h,'lower'),bottom,*(neg(L[f]) for f in edges))
            record((kind,h,'upper'),top,*(neg(H[f]) for f in edges))
    return keys,names,rows

def verify(n,rows,point,proof):
    """Check a nonnegative vector, or a nonnegative sum giving a contradiction."""
    if point is not None:
        assert proof is None and len(point)==n and min(point)>=0
        assert all(b+sum(a*point[j] for j,a in row.items())>=0 for b,row in rows)
    else:
        assert proof and all(type(i)==int and 0<=i<len(rows) and y>0 for i,y in proof.items())
        assert sum(rows[i][0]*y for i,y in proof.items())<0
        costs=[0]*n
        for i,y in proof.items():
            for j,a in rows[i][1].items():costs[j]+=y*a
        assert max(costs)<=0

def feasible(n,rows):
    """Dual simplex with zero objective, integer pivots and Bland's ordering."""
    from math import lcm,gcd
    bden=lcm(*(b.denominator for b,_ in rows))
    constraints=[]
    for b,col in rows:
        a=[0]*(n+1)
        for j,c in col.items():a[j]=c
        a[-1]=int(b*bden)
        assert Q(a[-1],bden)==b
        constraints.append(a)
    A=constraints
    B=list(range(n,n+len(rows)))
    N=list(range(n))
    d=1
    seen=set()
    while True:
        r=min((i for i,t in enumerate(A) if t[-1]<0),key=B.__getitem__,default=None)
        if r is None:
            x=[Q(0)]*n
            for i,k in enumerate(B):
                if k<n:x[k]=Q(A[i][-1],d*bden)
            ans=(x,None)
            break
        base=tuple(sorted(B))
        assert base not in seen
        seen.add(base)
        t=A[r]
        j=min((a for a in range(n) if t[a]>0),key=N.__getitem__,default=None)
        if j is None:
            y={k-n:-t[c] for c,k in enumerate(N) if k>=n and t[c]<0}
            if B[r]>=n:y[B[r]-n]=d
            common=gcd(*y.values())
            ans=(None,{i:w//common for i,w in sorted(y.items())})
            break
        v=t[j]
        B[r],N[j]=N[j],B[r]
        for i,row in enumerate(A):
            if i==r:continue
            u=row[j]
            if not u and v==d:continue
            other=[(v*x-u*y)//d for x,y in zip(row,t,strict=True)]
            other[j]=u
            A[i]=other
        A[r]=[-x for x in t]
        A[r][j]=d
        d=v
    verify(n,rows,*ans)
    return ans

def within(bounds,total):
    """Choose one number from each closed interval, with prescribed sum."""
    ans={a:lo for a,(lo,hi) in bounds.items()}
    spare=total-sum(ans.values())
    assert spare>=0
    for a,(lo,hi) in bounds.items():
        assert lo<=hi
        extra=min(spare,hi-lo)
        ans[a]+=extra
        spare-=extra
    assert spare==0
    return ans

def unroll(G,keys,sol,frozen=()):
    data=dict(zip(keys,sol,strict=True))
    z={(i,c,j):data.get(('z',i,c,j),Q(0)) for i in I for c in I for j in rest(i)}
    for i in G:
        for c in rest(i):
            z[i,c,c]=(4 if i in frozen else 1)-sum(z[i,c,j] for j in rest(i,c))
    L={f:data['L',*f] for f in E}
    U={f:4-data['H',*f] for f in E}
    return L,U,z

def orient(p,low,high,z):
    """Realize all prescribed lower envelopes using three shifts and four triangles."""
    P={f:4*sum(p[i-1] for i in f) for f in E}
    bounds={}
    for f in E:
        if 1 not in f:continue
        pair=(f,comp(f))
        bounds[f]=(max(low[k]-P[k] for k in pair),min(high[k]-P[k] for k in pair))
    s=within(bounds,Q(0))
    x={f:P[f]+s[f if 1 in f else comp(f)] for f in E}
    assert all(low[f]<=x[f]<=high[f] for f in E)
    assert all(sum(x[f] for f in E if i in f)==4+8*p[i-1] for i in I)
    y=z.copy()
    for c in I:
        tri=rest(c)
        for i in tri:y[i,c,c]=x[e(i,c)]
        a,b,d=tri
        def supply(i,j):return x[e(i,j)]-z[i,c,j]-z[j,c,i]
        def need(i):return 4-x[e(i,c)]-sum(z[i,c,j] for j in rest(i,c))
        A,B,C=supply(a,b),supply(a,d),supply(b,d)
        r,t,h=map(need,tri)
        assert min(A,B,C,r,t,h)>=0 and A+B+C==r+t+h
        l=max(Q(0),r-B,A-t)
        u=min(A,r,A+C-t)
        assert l<=u
        # The midpoint is independent of the order of the triangle.
        mid=(l+u)/2
        for i,j,amount in [(a,b,mid),(a,d,r-mid),(b,d,t-A+mid)]:
            y[i,c,j]+=amount
            y[j,c,i]+=supply(i,j)-amount
    assert min(z.values())>=0 and all(y[k]>=v for k,v in z.items())
    return {f:t/4 for f,t in x.items()},{k:t/4 for k,t in y.items()}

def check_orientation(p,x,y):
    assert set(x)==set(E) and min(x.values())>=0 and max(x.values())<=1
    assert {(i,c,j) for i in I for c in I for j in rest(i)}==set(y)
    assert min(y.values())>=0
    for i in I:
        assert sum(x[f] for f in E if i in f)==1+2*p[i-1]
        for c in I:
            assert sum(y[i,c,j] for j in rest(i))==int(c!=i)
            for j in rest(i):
                assert y[i,c,j]+y[j,c,i]==x[e(i,j)]

def check_family(P,family):
    for p,(x,y) in zip(P,family,strict=True):check_orientation(p,x,y)
    active=set()
    good=set()
    for i in I:
        v=[min(y[i,c,j] for _,y in family) for c in I for j in rest(i)]
        if sum(v)!=3:active.add(i)
        if all(sum(min(y[i,c,j] for _,y in family) for j in rest(i))>=Q(1,4) for c in rest(i)):
            good.add(i)
    return active,good

def name(indices):
    return ''.join(map(str,indices))

def parse_name(v):
    assert isinstance(v,str) and all(t in '1234' for t in v) and ''.join(sorted(set(v)))==v
    return tuple(map(int,v))

def proof(P):
    marks=summary(P)
    val,h=easy(*marks)
    frozen=I if val==0 else (h,) if val==6 else ()
    # For D>3/4 one certificate of infeasibility per group of size g+1 suffices.
    rejected={}
    for n in range(4,-1,-1):
        next_group={}
        for G in choose(I,n):
            keys,tags,A=system(*marks,G,frozen)
            x,negative=feasible(len(keys),A)
            if x is None:
                assert val is None
                next_group[name(G)]={'.'.join(map(str,tags[r])):y for r,y in negative.items()}
            else:
                return dict(group=name(G),fixed=name(frozen),solution=list(map(str,x)),
                            excluded=rejected,price=12-len(G)-2*len(frozen))
        rejected=next_group
    raise AssertionError('the empty group is always possible')

def certify(P,doc):
    """Check the price certificate without calling the simplex algorithm."""
    assert set(doc)=={'group','fixed','solution','excluded','price'}
    G=parse_name(doc['group'])
    frozen=parse_name(doc['fixed'])
    assert set(frozen)<=set(G)
    assert type(doc['price'])==int and doc['price']==12-len(G)-2*len(frozen)
    marks=summary(P)
    val,h=easy(*marks)
    if val is not None:
        assert val==doc['price'] and G==I and not doc['excluded']
    else:
        assert not frozen
    keys,tags,A=system(*marks,G,frozen)
    assert type(doc['solution'])==list
    x=list(map(number,doc['solution']))
    verify(len(keys),A,x,None)
    rejected=doc['excluded']
    expected=tuple(choose(I,len(G)+1))
    assert type(rejected)==dict and set(rejected)==set(map(name,expected))
    for group in expected:
        basis,labels,cuts=system(*marks,group)
        inv={'.'.join(map(str,t)):r for r,t in enumerate(labels)}
        assert len(inv)==len(labels)
        v=rejected[name(group)]
        assert type(v)==dict and set(v)<=set(inv)
        y={inv[i]:number(a) for i,a in v.items()}
        verify(len(basis),cuts,None,y)
    low,high,z=unroll(G,keys,x,frozen)
    family=[orient(p,low,high,z) for p in P]
    active,good=check_family(P,family)
    assert active==set(I)-set(frozen) and set(G)<=good
    assert 3*len(active)-len(active&good)==doc['price']
    return family

def certificate(points):
    P,q=zip(*points)
    outputs=proof(P)
    return dict(p=outputs,q=8*int(len(set(q))>1))

def check(points,document):
    assert set(document)=={'p','q'} and type(document['q'])==int
    assert document['q']==8*int(len({q for p,q in points})>1)
    family=certify([p for p,q in points],document['p'])
    return document['p']['price']+document['q'],family

def unique(items):
    assert len(items)==len(dict(items)),'duplicate key'
    return dict(items)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=Path,help='nonempty JSON array of [p,q] pairs')
    out=parser.add_mutually_exclusive_group()
    out.add_argument('--certificate',action='store_true',help='write exact JSON certificate to standard output')
    out.add_argument('--check',type=Path,help='check a JSON certificate without calling the LP solver')
    a=parser.parse_args()
    try:
        pts=profiles(json.loads(a.points.read_bytes()))
        doc=json.loads(a.check.read_bytes(),object_pairs_hook=unique) if a.check else certificate(pts)
        value,orientations=check(pts,doc)
    except (ValueError,OSError,TypeError,KeyError,IndexError,AssertionError,ZeroDivisionError) as err:
        if not a.check and isinstance(err,AssertionError):raise
        parser.error('invalid input or certificate '+str(err))
    if a.certificate:
        print(json.dumps(doc,sort_keys=True,separators=(',',':')))
    else:
        print(json.dumps(dict(price=value,p=doc['p']['price'],q=doc['q'],points=len(pts),
                              group=doc['p']['group'],fixed=doc['p']['fixed'],
                              exclusions=len(doc['p']['excluded'])),sort_keys=True))
if __name__=='__main__':main()
