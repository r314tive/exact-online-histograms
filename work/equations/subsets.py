"""Independent test of inclusion minimality of the cyclic sixteen.

Input is only the 92 integer witnesses. Projected cells and all 65535
proper subsets are reconstructed. For exceptional fibers we use the
3 by 3 multiplication matrix in Q[w]/(G), exact interpolation and Sturm
chains. Every one-point deletion gets a separate exterior-rank check.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,combinations
from math import gcd,lcm,prod
from pathlib import Path
import json,sys
if not __debug__:raise SystemExit('enable assertions')
grid=(-1,0,1)
def f(x,y,z):
    return x*y*(y+1)+y*z*(z+1)+z*x*(x+1)+2*x*y*z
S=tuple(p for p in product(grid,repeat=3) if f(*p)==0)
assert len(S)==16
P=1009
def exps(n,d):
    return [t for t in product(range(d+1),repeat=n) if sum(t)<=d]

def rref(rows):
    basis={}
    for row in rows:
        v=[x%P for x in row]
        for j,w in basis.items():
            f=v[j]
            if f:
                v=[(a-f*b)%P for a,b in zip(v,w)]
        if any(v):
            j=next(k for k,a in enumerate(v) if a)
            t=pow(v[j],-1,P)
            v=[a*t%P for a in v]
            for k,w in basis.items():
                if w[j]:
                    basis[k]=[(b-w[j]*a)%P for a,b in zip(v,w)]
            basis[j]=v
    return basis

def row(pt,mons):
    return [prod(x**k for x,k in zip(pt,t)) for t in mons]

def deletion(p):
    pts=[q for q in S if q!=p]
    mons=exps(3,3)
    piv=rref(row(q,mons) for q in pts)
    assert len(piv)==15
    null=[]
    for i in sorted(set(range(20))-set(piv)):
        v=[int(j==i) for j in range(20)]
        for j,g in piv.items():v[j]=-g[i]
        assert all(sum(x*y for x,y in zip(row(q,mons),v))%P==0 for q in pts)
        null.append(v)
    def derivative(q,h):
        return [sum(c*t[h]*prod(x**(k-int(j==h)) for j,(x,k) in enumerate(zip(q,t)))
                    for c,t in zip(u,mons) if t[h])%P for u in null]
    test=[]
    for q in pts:
        for i,j in combinations(range(3),2):
            a,b=derivative(q,i),derivative(q,j)
            test.append([a[u]*b[v]-a[v]*b[u] for u,v in combinations(range(5),2)])
    assert len(rref(test))==10

@lru_cache(None)
def indep(points,d):
    return len(rref(row(q,exps(2,d)) for q in points))==len(points)

@lru_cache(None)
def conditions(cnt):
    cells=tuple(q for q in product(grid,repeat=2) if q!=(1,1))
    J=frozenset(p for p,k in zip(cells,cnt) if k)
    M=frozenset(p for p,k in zip(cells,cnt) if k>=2)
    B=frozenset(p for p,k in zip(cells,cnt) if k>=3)
    assert indep(J,3)
    if len(J)<=7:
        return int(indep(M,2) and all(indep(M|{p},2) for p in J-M) and
                   indep(B,1) and all(indep(B|{p},1) for p in M-B))
    if B or len(M)>4:return 0
    return 2 if all(indep(M|{(1,1),p},2) for p in J-M) else 0

def test_interp(pts):
    out=0
    for i in range(3):
        vec=[q[i:]+q[:i] for q in pts]
        c=Counter(q[1:] for q in vec)
        assert not c[(1,1)]
        a=conditions(tuple(c[q] for q in product(grid,repeat=2) if q!=(1,1)))
        if a==1:return 1
        if a==2 and len(rref([1,*q] for q in vec if c[q[1:]]==1))==4:
            out=2
    return out

def trim(a):
    while a and not a[-1]:a.pop()
    return a
def scaled(a):
    den=lcm(*(q.denominator for q in a))
    vals=[int(q*den) for q in a]
    g=gcd(*vals)
    return [v//g for v in vals] if g else []
def rem(a,b):
    v=trim(list(a))
    assert b and b[-1]
    while len(v)>=len(b):
        x=Q(v[-1],b[-1])
        for j,z in enumerate(reversed(b),1):
            v[-j]-=x*z
        trim(v)
    return v

def roots(a):
    a=scaled(trim(a[:]))
    assert a
    if len(a)==1:return 0
    seq=[a,scaled([j*x for j,x in enumerate(a) if j])]
    while True:
        t=scaled([-x for x in rem(*seq[-2:])])
        if not t:break
        seq.append(t)
    def changes(s):
        signs=[(g[-1]*s**(len(g)-1))>0 for g in seq]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return changes(-1)-changes(1)
def val(a,x):
    return sum(c*x**i for i,c in enumerate(a))
def rootset(a):
    t={x for x in grid if not val(a,x)}
    assert roots(a)==len(t)
    return t

def interp(values):
    out=[Q(0)]*len(values)
    basis=[Q(1)]
    for j,y in enumerate(values):
        z=Q(y-val(out,j),val(basis,j))
        for i,t in enumerate(basis):out[i]+=z*t
        basis=[a-j*b for a,b in zip([0]+basis,basis+[0])]
    return scaled(trim(out))

def norm(f,g):
    v=[rem([0]*i+f,g)+[0]*3 for i in range(3)]
    def term(a,b,c):
        return v[0][a]*v[1][b]*v[2][c]
    return sum(term(i,(i+1)%3,(i+2)%3)-term(i,(i+2)%3,(i+1)%3) for i in range(3))

powers=sorted([p for p in exps(3,3) if max(p)<3],key=lambda t:(sum(t),t))
def certify(pts,entry):
    _,j,A,a,B,b=entry
    assert type(j)==int and j in range(3) and A and B
    assert len(a)==len(b)==17 and all(type(x)==int for x in [A,B,*a,*b])
    target={p[j:]+p[:j] for p in pts}
    got=set()
    for u in grid:
        def polys(v):
            f=[A*(v**3-v),0,0]
            g=[0,-B,0,B]
            for t,h,k in zip(powers,a,b):
                l,m,r=t[j:]+t[:j]
                f[r]+=h*u**l*v**m
                g[r]+=k*u**l*v**m
            return f,g
        # Coefficient in row i, column j has v-degree at most 3+i-j
        # because monic reduction never increases total degree. Thus deg<=9.
        N=interp([norm(*polys(v)) for v in range(10)])
        assert N
        for v in rootset(N):
            f,g=polys(v)
            while f:=trim(f):
                g,f=f,rem(g,f)
            for w in rootset(g):got.add((u,v,w))
    assert got==target
def distinct(items):
    assert len(dict(items))==len(items)
    return dict(items)

def run(file):
    cert=json.loads(file.read_text(),object_pairs_hook=distinct)
    assert len(cert)==92
    print('PASS counted',len(cert),'certificates')
    for p in S:deletion(p)
    print('PASS mod',P,'evaluation rank 15 and exterior rank 10 for 16 deletions',flush=True)
    stats=Counter()
    exceptional=set()
    for mask in range(1,2**16-1):
        pts=[q for i,q in enumerate(S) if mask>>i&1]
        h=test_interp(pts)
        stats[h]+=1
        if not h:
            rep=min(sum(1<<S.index(q[i:]+q[:i]) for q in pts) for i in range(3))
            if rep not in exceptional:
                exceptional.add(rep)
                tmp=[q for i,q in enumerate(S) if rep>>i&1]
                certify(tmp,cert.pop(str(rep)))
    assert not cert and len(exceptional)==92 and stats=={1:65082,2:188,0:264}
    print('PASS 65082 small projections, 188 eight-cell tests, 264 explicit triples in 92 classes')
    print('PASS 65535 proper subsets including the empty set')
def controls(file):
    table=json.loads(file.read_text(),object_pairs_hook=distinct)
    key='32767'
    pts=S[:-1]
    cert=table[key]
    certify(pts,cert)
    def reject(task,label):
        try: task()
        except AssertionError:print('PASS rejected',label)
        else:raise AssertionError(label+' accepted')
    for idx,tag in [(1,'rotation'),(2,'first scale'),(3,'first polynomial'),
                    (4,'second scale'),(5,'second polynomial')]:
        entry=json.loads(json.dumps(cert))
        if idx==1:entry[idx]=(entry[idx]+1)%3
        elif idx in (2,4):entry[idx]=0
        else:entry[idx][0]+=1
        reject(lambda:certify(pts,entry),tag)
    reject(lambda:certify(S,cert),'moved target')
    reject(lambda:rootset([16,-8,1]),'unlisted double root')
    reject(lambda:rootset([-2,0,1]),'unlisted irrational roots')
    reject(lambda:rootset([]),'identically zero norm')
    reject(lambda:distinct([('a',1),('a',1)]),'repeated witness key')

if __name__=='__main__':
    assert roots([1,-2,1])==1 and roots([-4,0,1])==2 and roots([1,0,1])==0
    if len(sys.argv)>2:raise SystemExit('subsets.py [witnesses.json]')
    path=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).with_name('orbits')/'witnesses.json'
    controls(path)
    run(path)
