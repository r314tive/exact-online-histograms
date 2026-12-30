"""Independent coefficientwise audit of the six-axis arc.
Adapted from critic-complete/audit.py. Only JSON and Python stdlib.
Check stop-seven preparation and all degree bounds before the profile test.
"""
import argparse, os, sys, json, gzip, math, time
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations as pairs, combinations_with_replacement as cwr, product
from pathlib import Path
from hashlib import sha256


if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")
# SHA256 of compact, sorted-key JSON of machine179.layers[0].
LAYER0_HASH='9700e8008f00c0278dfb7e82e3aca5b72bca1103ffbf54b713c899b5f76cb342'
FAMILIES={'six':('beyond-t','six',8,F(41,4),F(10310255,10**6))}
def canonical_hash(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def log(*args):print(*args,flush=True)
def object_unique(kv):
    assert len(dict(kv))==len(kv)
    return dict(kv)
def load(p):
    data=p.read_bytes()
    if p.suffix=='.gz':data=gzip.decompress(data)
    log(sha256(data).hexdigest(),p.name)
    return json.loads(data,object_pairs_hook=object_unique)
class P(tuple):
    """Polynomial in one variable with increasing powers. Empty for zero."""
    def __new__(cls,v=()):
        if isinstance(v,P):return v
        seq=[F(v)] if isinstance(v,(F,int)) else list(v)
        while seq and not seq[-1]:seq.pop()
        return tuple.__new__(cls,seq)
    def __add__(a,b):
        if not b:return a
        if not a:return P(b)
        return addp(a,P(b))
    __radd__=__add__
    def __neg__(a):return P(-v for v in a)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if not a or not b:return ZERO
        if b==1 or b==ONE:return a
        if a==ONE:return P(b)
        return mulp(a,P(b))
    __rmul__=__mul__
    def __truediv__(a,b):
        if isinstance(b,(F,int)):return a*F(1,b)
        q,r=divp(a,b)
        assert not r,('not exact',a,b,r)
        return q
    def __call__(a,t):
        out=F()
        for v in reversed(a):out=t*out+v
        return out
    def prime(a):return P(i*a[i] for i in range(1,len(a)))
    def degree(a):return len(a)-1
    def primitive(a):
        if not a:return ZERO
        den=math.lcm(*(x.denominator for x in a))
        ns=[x.numerator*(den//x.denominator)for x in a]
        gcd=math.gcd(*ns)
        return P(F(x//gcd) for x in ns)
@lru_cache(maxsize=40000)
def addp(a,b):
    if len(a)>len(b):a,b=b,a
    return P([u+v for u,v in zip(a,b)]+list(b[len(a):]))
@lru_cache(maxsize=40000)
def mulp(a,b):
    if len(a)>len(b):a,b=b,a
    if len(a)==1:return P(a[0]*t for t in b)
    out=[F()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:out[i+j]+=x*y
    return P(out)
@lru_cache(maxsize=15000)
def divp(a,b):
    assert b
    c=list(a)
    out=[F()]*(len(a)-len(b)+1)
    while len(c)>=len(b):
        k=len(c)-len(b)
        t=out[k]=c[-1]/b[-1]
        for j,x in enumerate(b):c[j+k]-=x*t
        assert not c[-1]
        while c and not c[-1]:c.pop()
    return P(out),P(c)
ZERO,ONE,X=P(),P(1),P([F(),F(1)])
SIX=-13*X*X+148*X-144
MOD={'six':(SIX,(13*X-74)/2,901,'six-endpoint')}
def sign(x):
    return (x>0)-(x<0)
def endpoint(x):
    if not isinstance(x,P):return lambda p:sign(p(x))
    assert len(x)==3
    a,b,c=x[2],x[1],x[0]
    vertex=-b/(2*a)
    assert a*x(vertex)<0
    @cache
    def at_root(p):
        r=divp(p,x)[1]
        if len(r)<=1:return sign(r[0]) if r else 0
        q=-r[0]/r[1]
        # On the increasing side of a monic quadratic the sign changes
        # only at the larger root. Multiplication by a makes it increasing.
        return sign(r[1])*(1 if q<=vertex else -sign(a*x(q)))
    return at_root
for poly,rad,square,_ in MOD.values():
    assert not divp(rad*rad-square,poly)[1]
    assert math.isqrt(square)**2!=square and endpoint(poly)(rad)>0
def variations(seq):
    vals=[a for a in seq if a]
    return sum(u!=v for u,v in zip(vals,vals[1:]))
class Signs:
    """Prove nonnegativity by removing boundary factors and counting roots.

    All domain polynomials here are either identically zero or strictly
    positive in the open interval. We reject unresolved interior roots.
    """
    def __init__(self,l,r):
        assert not (isinstance(l,P) and isinstance(r,P))
        self.left,self.right=l,r
        self.left_factor=l if isinstance(l,P) else X-l
        self.right_factor=r if isinstance(r,P) else r-X
        self.sl,self.sr=endpoint(l),endpoint(r)
        if self.sr(self.left_factor)<0:self.left_factor=-self.left_factor
        if self.sl(self.right_factor)<0:self.right_factor=-self.right_factor
        assert self.sr(self.left_factor)>0 and self.sl(self.right_factor)>0
        if isinstance(l,P):
            assert l[2]>0 and self.sr(l.prime())>0 and self.sr(l)>0
        if isinstance(r,P):
            assert self.sl(r)*sign(r[2])<0
        if not isinstance(l,P) and not isinstance(r,P):assert l<r
        self.stats=Counter()
    @cache
    def status(self,p):
        """0 if zero, 1 or 2 if certified positive inside or throughout, -1 otherwise.
        A root inside is deliberately inconclusive, even when it could be double.
        """
        if not p:return 0
        return self.primitive_status(p.primitive())
    @cache
    def primitive_status(self,p):
        if len(p)==1:return 2 if p[0]>0 else -1
        left,right=self.sl(p),self.sr(p)
        if left<0 or right<0:return -1
        self.stats['polys']+=1
        self.stats['left_zero']+=int(left==0)
        self.stats['right_zero']+=int(right==0)
        while not self.sl(p):p=p/self.left_factor
        while not self.sr(p):p=p/self.right_factor
        if self.sr(p)<0 or self.sl(p)<0:return -1
        seq=[p]
        if len(p)>1:
            seq.append(p.prime().primitive())
            while True:
                rem=divp(seq[-2],seq[-1])[1]
                if not rem:break
                seq.append((-rem).primitive())
        n=variations(map(self.sl,seq))-variations(map(self.sr,seq))
        assert n>=0
        if n>0:
            self.stats['interior_identity_fail']+=1
            return -1
        return 2 if left and right else 1
    def pos(self,p):assert self.status(p)==2,p
    def nonneg(self,p):assert self.status(p)>=0,p


def check_parameters(name):
    folder,stem,n,l,r=FAMILIES[name]
    nodes=tuple(l+(r-l)*i/n for i in range(n+1))
    left,right=l,SIX
    sig=Signs(left,right)
    assert sig.sr(X-r)==1 and sig.sl(X-l)==0
    extras=tuple((a+b)/2 for a,b in zip(nodes[:5],nodes[1:]))
    assert len(set(nodes+extras))==14
    assert all(sig.sl(X-t)<=0<=sig.sr(X-t) for t in nodes+extras)
    G=X-4
    A=X*G
    N=X*(7*X-64)
    Q=(135*G+N-4*A)/6
    H=X*G*Q
    B=G*H
    Z=G*B
    maxpair=4
    assert (H.degree(),B.degree(),Z.degree())==(4,5,6)
    assert 7*X*X*G-(N+64*G)*X+4*N==ZERO
    sig.pos(14*X*G-N-64*G)
    assert N.prime()*G-N*G.prime()==7*G*G+144
    assert 2*(N-A)==X*(12*G-72)
    assert 3*SIX==(108-4*X)*G-5*N
    poly,rad,_,_=MOD[name]
    sig.nonneg(poly)
    sig.pos(-poly.prime())
    assert sig.sr(poly)==0
    assert not sig.sr(65*N-(1108-8*rad)*G)
    assert not sig.sr(10*(N-A)-(93-3*rad)*A)
    assert not sig.sr(X*(37-rad)-72)
    assert N(l)/G(l)==F(1271,100) and 2*N(l)/A(l)-2==F(12,25)
    sig.pos(5*A-16*(N-A))
    for p in (A,N):sig.pos(p.prime()*G-p*G.prime())
    sig.pos(N.prime()*A-N*A.prime())
    tests=Signs(left,right)
    q=(r+l)/2
    assert tests.status((X-q)*(X-q))==-1
    assert tests.status((X-q)*(X-(2*r+l)/3))==-1
    assert tests.status(sig.left_factor*sig.right_factor)==1
    if isinstance(left,P) or isinstance(right,P):
        direction=-1 if isinstance(left,P) else 1
        base=l if direction==-1 else r
        unit=F(direction,10**12)
        a,b=base+unit,base+2*unit
        hidden=(X-a)*(X-b)
        assert sig.sl(hidden)>0 and sig.sr(hidden)>0 and all(hidden(v)>0 for v in nodes)
        assert hidden((a+b)/2)<0 and tests.status(hidden)==-1
        assert tests.stats['interior_identity_fail']==3
        log('PASS narrow negative polynomial beyond nodes, roots',a,b)
    assert (Z*H/B).degree()=={7:3,3:2,8:5}[n]
    assert (Z*H).degree()<={7:10,3:5,8:13}[n]
    mix=Z*H
    M=[G]*188
    M[170]=(4*A-N)/3
    M[175]=(2*A+N)/3
    M[180]=M[185]=N
    for i in (172,177,182):M[i]=F(75,2)*G-M[i+3]
    M[167]=45*G-A-M[170]
    M[168]=F(75,2)*G-A
    E=[ONE]*166+[B*M[i]/G for i in range(166,186)]+[H]*2
    for p in (G,A,N,Q,150*G-4*N,Z,mix,B,*E):sig.pos(p)
    sig.pos(2*(150*G-4*N)-3*A)
    for i in (167,168,172,177,182):sig.nonneg(M[i]+N-F(75,2)*G)
    assert 3*M[175]==2*A+N
    move=M[167]+N-F(75,2)*G
    assert max(((Z*v)/G).degree() for v in M)=={7:6,3:2,8:7,0:0}[n]
    assert max(v.degree() for v in E)<=n
    log('PASS all scales, derivatives, endpoint identities and interpolation grid')
    log('Interpolation nodes',list(map(str,nodes)))
    @cache
    def newton(values):
        assert len(values)==n+1
        if not any(values):return ZERO
        differences=list(values)
        result=ZERO
        basis=ONE
        for k,t in enumerate(nodes):
            result+=basis*differences[0]
            basis*=X-t
            differences=[(b-a)/(nodes[j+k+1]-nodes[j]) for j,(a,b) in enumerate(zip(differences,differences[1:]))]
        assert result.degree()<=n and all(result(t)==v for t,v in zip(nodes,values,strict=True))
        return result
    return n,nodes,sig,newton,A,N,G,Z,mix,M,E,maxpair,B,Q,move

alph=range(5)
branches=range(-1,5)
windows=list(cwr(alph,5))
idx={h:i for i,h in enumerate(windows)}
old=list(cwr(alph,4))
plus_old=[tuple(idx[tuple(sorted((*u,c)))] for c in alph) for u in old]
corners=tuple(product(range(1,5),range(5,9)))
empty=(ZERO,)*9
def addv(u,v):return tuple(a+b for a,b in zip(u,v,strict=True))
def diffv(u,v):return tuple(a-b for a,b in zip(u,v,strict=True))
def evalv(u,a,b):return u[0]+u[a]+u[b]
def sparse(row,k,prefix):
    """Read the rational centre. Each transition is a joint probability.
    For the article's scaled table T these numbers are T/56.
    """
    read=row[prefix+'read']
    assert len(read)==5
    pairs={}
    for c,h in enumerate([row[prefix+'skip'],*read],-1):
        for j,r in h.items():
            n=int(j)
            assert str(n)==j and 0<=n<k and 0<F(r)<=1
            if not prefix:assert c==-1 or c in windows[n]
            pairs[c,n]=F(r)
    return pairs
def read_machine(data):
    doc,axes=data
    assert set(doc)=={'k','layers'} and doc['k']==5
    a,b,c=doc['layers']
    assert [len(z) for z in (a,b,c)]==[126,179,188]
    for row in a+b:
        assert set(row)=={'read','skip','next_read','next_skip'}
    for row in c:assert set(row)=={'read','skip'}
    columns=[{}for _ in c]
    for u,row in enumerate(b):
        for (z,i),w in sparse(row,188,'next_').items():columns[i][u,z]=w
    laws=[{key:(r,*([F()]*8)) for key,r in sparse(row,126,'').items()} for row in c]
    seen=set()
    for flag,i,z,j,*f in axes:
        assert flag==1 and 166<=i<188 and (i,z,j)not in seen and len(f)==8
        seen.add((i,z,j))
        t=tuple(map(F,f))
        assert any(t)and sum(t[:4])==sum(t[4:])==0
        laws[i][z,j]=(laws[i][z,j][0],*t)
    return (a,[(row['read'],row['skip'])for row in b]),columns,laws


class Control:
    """Recompute Bernstein signs by homogenizing monomials directly.

    The k-th coefficient of (1+t)^n p((L+Y t)/(1+t)) is binom(n,k)
    times the Bernstein control on [L,Y]. At most one endpoint is irrational.
    Reverse the parameter direction to handle irrational left endpoints.
    """
    def __init__(self,n,sig,B):
        self.n,self.sig,self.B=n,sig,B
        self.count=Counter()
        self.factors=[]
        rev=isinstance(sig.left,P)
        l=sig.right if rev else sig.left
        self.at=sig.sl if rev else sig.sr
        for k in range(n+1):
            row=[]
            for j in range(n+1):
                row.append(P([F(math.comb(j,i)*math.comb(n-j,k-i))*l**(j-i)
                              for i in range(min(j,k)+1)]))
            self.factors.append(row)
        assert self.transform(ONE)==tuple(P(math.comb(n,k))for k in range(n+1))
        if n:assert self.transform(X)[0]==P(l) and self.transform(X)[-1]==X
    @cache
    def transform(self,p):
        assert len(p)<=self.n+1
        self.count['unique transformed']+=1
        return tuple(sum((f*v for f,v in zip(row,p) if f and v),ZERO) for row in self.factors)
    @cache
    def good(self,p):
        self.count['unique nonnegative']+=1
        return all(self.at(q)>=0 for q in self.transform(p))
    def total_variation(self,i,E,A,N,G,ps,q):
        if not q:bound=(E*2*G)/A
        elif i in (173,178,183):bound=E/60
        else:bound=3*self.B/4
        if q:self.sig.nonneg(E*3*G-bound*(150*G-4*N))
        self.count['TV transfers']+=1
        columns=[self.transform(p) for p in ps]
        signs=[set(map(self.at,col)) for col in columns]
        movement=any(s in ({1},{-1}) for s in signs)
        tight=all(len(s-{0})<=1 for s in signs)
        for limit,*row in zip(self.transform(2*bound),*columns,strict=True):
            residual=limit-sum((p if self.at(p)>=0 else -p for p in row),ZERO)
            r=self.at(residual)
            assert r>=0,(i,'control TV')
            tight=tight and r==0
            self.count['TV coefficient inequalities']+=1
        return movement,tight

def reconstruct(path,compare,first,mid,rawT,Z,E,polys,modulus,radical,square):
    """Materialize the exact table in Q(sqrt(square)), deriving each entry
    from Q[X] modulo the minimal polynomial, before reading any stored export.
    The positive embedding is fixed by the choice of the larger root.
    """
    def same(p):
        return not divp(p,modulus)[1]

    assert same(radical*radical-square)
    assert math.isqrt(square)**2!=square and len(radical)==2

    @cache
    def coords(p):
        # Express p = a + b*radical in the two-dimensional quotient.
        rem=divp(p,modulus)[1]
        a,b=(tuple(rem)+(F(),F()))[:2]
        return a-b*radical[0]/radical[1],b/radical[1]

    def sign_pair(a,b):
        if not b or sign(a)==sign(b):return sign(a)
        if not a:return sign(b)
        return sign(a)*sign(a*a-b*b*square)

    @cache
    def encode(p,den,probability=False):
        a,b=coords(p)
        u,v=coords(den)
        assert sign_pair(u,v)>0
        norm=u*u-v*v*square
        x,y=(a*u-b*v*square)/norm,(b*u-a*v)/norm
        if probability:
            assert sign_pair(x,y)>=0 and sign_pair(1-x,-y)>=0
        text=str(x)+('~'+str(y) if y else '')
        left,token,right=text.partition('~')
        back=P(F(left))+F(right if token else 0)*radical
        assert same(back*den-p)
        return text

    rows=[]
    counts=Counter()
    for i,(reads,skip)in enumerate(mid):
        row={'read':reads,'skip':skip,'next_skip':{},'next_read':[{}for _ in alph]}
        for c,edges in rawT[i].items():
            for j,value in edges.items():
                probability=encode(value,Z,True)
                if probability!='0':
                    dest=row['next_skip'] if c==-1 else row['next_read'][c]
                    dest[str(j)]=probability
                    counts['transitions']+=1
        rows.append(row)

    laws=[]
    axes=[]
    for i,(_,law) in enumerate(polys):
        record={'read':[{}for _ in alph],'skip':{}}
        for (c,j),v in sorted(law.items()):
            if c==-2:continue            # formal key for total preparation
            centre=encode(v[0],E[i],True)
            slopes=[encode(p,E[i])for p in v[1:]]
            if centre!='0':
                dest=record['skip'] if c==-1 else record['read'][c]
                dest[str(j)]=centre
                counts['raw laws']+=1
            if any(t!='0' for t in slopes):
                assert centre!='0'
                axes.append([1,i,c,j,*slopes])
        laws.append(record)
    counts['axis vectors']=len(axes)
    doc={'k':5,'layers':[first,rows,laws]}
    payload=(json.dumps([doc,axes],sort_keys=True,separators=(',',':'))+'\n').encode()
    log('PASS reconstructed',path.name,'square root',square,dict(counts))
    log('Reconstructed uncompressed SHA256',sha256(payload).hexdigest())
    if compare:
        assert gzip.decompress(path.read_bytes())==payload
        log('PASS stored export byte equality',path.name)


def norm_check(i,law,E,A,N,G,sig,exact,meters,control):
    q=i in {167,168,172,173,177,178,182,183}
    axis=range(5,9) if q else range(1,5)
    forbidden=range(1,5) if q else range(5,9)
    assert all(not any(v[t]for t in forbidden) for v in law.values())
    if i<166:
        assert all(not any(v[1:]) for v in law.values())
        return
    num,den=(3*G,150*G-4*N) if q else (2*G,A)
    mover=None
    strict_control=False
    for c in alph:
        out={}
        for (z,j),v in law.items():
            if z in (-1,c):out[j]=addv(v,out.get(j,empty))
        for a,b in pairs(axis,2):
            fixed=ZERO
            undecided=[]
            for j,v in out.items():
                p=v[a]-v[b]
                if not p:continue
                if sig.status(p)>0:h=p
                elif sig.status(-p)>0:h=-p
                else:
                    undecided.append(p)
                    continue
                fixed+=h
                if mover is None and sig.status(h)==2:mover=(c,j,a,b)
            moving,tight=control.total_variation(i,E,A,N,G,[v[a]-v[b] for v in out.values()],q)
            strict_control=strict_control or moving
            if tight:exact[2].setdefault(i,(c,a,b))
            meters['uncertain signs']+=len(undecided)
            meters['transfers']+=1
            for signs in product([-1,1],repeat=len(undecided)):
                absolute=fixed+sum((p*s for p,s in zip(undecided,signs)),ZERO)
                diff=2*num*E-absolute*den
                assert sig.status(diff)>=0,(i,c,a,b,'TV',diff)
                if not diff:exact[q].setdefault(i,(c,a,b))
                meters['absolute bounds']+=1
    assert strict_control and mover is not None,('no strictly changing observable',i)
    meters['q price' if q else 'p price']+=1


def certify(name,data,reference,exports):
    log('BEGIN',name)
    n,nodes,sig,newton,A,N,G,Z,mix,M,E,maxpair,B,Q,move=check_parameters(name)
    folder,stem,*_=FAMILIES[name]
    data=data/folder
    files=[data/f'{stem}-{k}.json.gz' for k in range(n+1)] if n else [data/f'{stem}.json.gz']
    records=[read_machine(load(p)) for p in files]
    first,mid=records[0][0]
    assert all(r[0]==(first,mid) for r in records)
    assert canonical_hash(first)==LAYER0_HASH
    if reference is not None:assert first==reference
    vanished={}
    meters=Counter()
    control=Control(n,sig,B)
    mins={}
    exact=({}, {}, {})
    # rawT contains scaled incoming probabilities. Precompute complete
    # effects per source branch so all word identities are polynomial.
    rawT=[defaultdict(dict) for _ in mid]
    polys=[]
    deg=defaultdict(Counter)
    @cache
    def allowed(v):
        return all(sig.status(evalv(v,a,b))>=0 and control.good(evalv(v,a,b)) for a,b in corners)
    def interpolate(v,z):
        return newton(tuple(y*z(t) for t,y in zip(nodes,v,strict=True)))
    def winner(arr):
        for v in arr:
            if all(allowed(diffv(w,v))for w in arr):return v
        raise AssertionError(('no common minimizer',arr))
    for i in range(188):
        kind=0 if i<166 else 1 if i<186 else 2
        # Write the stored coordinate as p/E[i] and the transition as t/Z.
        # Multiplication by mix = Z*H makes the product W*p with W in Q[X].
        # Polynomial division rejects every nonzero remainder.
        col=[r[1][i] for r in records]
        incoming=ZERO
        W={}
        for u,c in sorted(set().union(*col)):
            t=interpolate([a.get((u,c),0)for a in col],Z)
            sig.nonneg(t)
            assert control.good(t)
            if not sig.sr(t):vanished[u,c,i]=t
            incoming+=t
            assert t
            rawT[u][c][i]=t
            if kind==1:
                assert ((t*G)/(Z*M[i])).degree()==0
            W[u,c]=(t*mix)/(Z*E[i])
            deg[kind,'T'][t.degree()]+=1
            deg[kind,'mix-multiplier'][W[u,c].degree()]+=1
        sig.pos(incoming)
        laws=[r[2][i] for r in records]
        law={}
        summed=[empty]*6
        if i<166:assert all(w==laws[0] for w in laws)
        for key in sorted(set().union(*laws)):
            c,j=key
            v=tuple(interpolate(component,E[i]) for component in zip(*(w.get(key,(F(),)*9) for w in laws),strict=True))
            assert v[0] and allowed(v),(i,key)
            assert not sum(v[1:5],ZERO) and not sum(v[5:],ZERO)
            for x in v:
                if x:
                    deg[kind,'law'][x.degree()]+=1
                    if i>=186:assert x.degree()<=maxpair
            summed[c]=addv(summed[c],v)
            law[key]=v
        for c in alph:assert addv(summed[c],summed[-1])==(E[i],*empty[1:])
        norm_check(i,law,E[i],A,N,G,sig,exact,meters,control)
        assert all(any((c,j) not in law for c in alph) for j in range(126))
        prep=empty
        for h,js in zip(old,plus_old,strict=True):
            w=winner([law.get((c,j),empty)for c,j in enumerate(js)])
            mins[i,h]=w
            prep=addv(prep,w)
            meters['common minima']+=1
        law[-2,-1]=prep
        polys.append((W,law))
        deg[kind,'mix upper'][max(v.degree() for v in W.values())+
                            max(x.degree() for row in law.values() for x in row)]+=1
    assert meters['common minima']==13160
    assert meters['p price']==14 and meters['q price']==8
    assert exact[0] and exact[1]
    limits={0:(0,0,0),3:(5,5,5),7:(9,10,10),8:(12,13,12)}[n]
    actual=tuple(max(deg[k,'mix upper']) for k in range(3))
    assert all(v<=b for v,b in zip(actual,limits,strict=True)),actual
    assert meters['exception']==0
    log('PASS mix summand degrees (0-165,166-185,186-187)',actual,'limits',limits)
    poly,rad,square,stem=MOD[name]
    assert len(vanished)>0
    summary=Counter()
    for key,t in sorted(vanished.items()):
        mult,p=0,t
        while not divp(p,poly)[1]:
            mult+=1
            p=p/poly
        assert mult>0 and sig.sr(p)>0
        ratio=(p*G)(nodes[0])/Z(nodes[0])
        prop=(p*G==Z*ratio)
        summary[mult,prop]+=1
        log('Contact',key,mult,str(ratio) if prop else 'nonconstant')
    log('PASS right contact classification',dict(summary))
    assert {170,186,187}<=exact[0].keys()
    assert 177 in exact[1]
    assert meters['transfers']==660 and control.count['TV coefficient inequalities']==660*(n+1)
    reconstruct(data/(stem+'.json.gz'),exports,first,mid,rawT,Z,E,polys,poly,rad,square)
    log('PASS independently homogenized controls',dict(control.count))
    log('PASS direct sign, price, preparation checks',dict(meters))
    log('TV equality witnesses (c, a, b), q vertices numbered 5..8',exact[:2])
    log('Tight scaled transfers with coefficientwise stable signs',sorted(exact[2]))
    log('Sturm stats on certificate polynomials',dict(sig.stats))
    for key,val in sorted(deg.items()):log('Degree',key,dict(sorted(val.items())))
    return first,mid,rawT,Z,mix,polys

@cache
def target(h):
    """Output at a stop following history h, optimal skip, residual read by input,
    maximal preparation with full knowledge. Sample all 5-position subsets.
    """
    den=math.comb(len(h)+1,5)
    obs=[]
    for c in alph:
        full=tuple(sorted((*h,c)))
        count=Counter(idx[h5]for h5 in pairs(full,5))
        assert sum(count.values())==den
        obs.append(count)
    exact={}
    for j in set().union(*obs):
        k=min(v[j] for v in obs)
        if k:exact[-1,j]=F(k,den)
        for c in alph:
            if obs[c][j]!=k:
                assert c in windows[j]
                exact[c,j]=F(obs[c][j]-k,den)
    maximal=sum(min(exact.get((c,j),F()) for c,j in enumerate(js))for js in plus_old)
    return exact,maximal

def deficit6(h,t,b,a,e):
    """Return 6*336 times prescribed deficit at the indicated corner,
    with index e in 1..4. Fixed part from width.tex section 1.
    """
    count=Counter(h)
    if len(count)==5:
        r=next(k for k in count if count[k]==2)
        if r==0:return 136 if b==0 else 24
        return (64 if t in (0,r) else 32) if b==r else 0
    if len(count)==4 and count[0] in (2,3):
        i=next(k for k in alph if k not in count)
        return count[0]*((16+2*(e==i) if b==0 else 7 if b==i else 8)+8*(a==i))
    return 0
def check_row(out):
    masses=[sum((f for (c,j),f in out.items()if z==c),F()) for z in branches]
    assert all(masses[c+1]+masses[0]==1 for c in alph)
    return dict(zip(branches,masses))
def prepared(rows):
    return sum(min(rows.get((c,i),F()) for c,i in enumerate(js)) for js in plus_old)
def prefix_checks(first,mid,rawT,Z,mix,polys,field=False):
    t6=[]
    for i,rec in enumerate(first):
        h=windows[i]
        out=sparse(rec,126,'')
        assert out==target(h)[0]
        assert prepared(out)==target(h)[1]
        mass=check_row(out)
        t=sparse(rec,179,'next_')
        assert mass==check_row(t)
        t6.append(t)
    mid_observed=[]
    for i,(r,s) in enumerate(mid):
        out=sparse({'read':r,'skip':s},126,'')
        mass=check_row(out)
        for c in branches:assert sum(rawT[i][c].values(),ZERO)==Z*mass[c]
        mid_observed.append(out)
    m7=list(map(prepared,mid_observed))
    # Separate branch contributions live in Q[x]. The expected source-side
    # effects need not be constant as the curve parameter changes.
    effects=defaultdict(lambda:defaultdict(P))
    for W,law in polys:
        for branch,weight in W.items():
            dest=effects[branch]
            for (last,h),value in law.items():
                for j,p in enumerate(value):
                    if p:dest[last,h,j]+=weight*p
    effects={branch:{k:v for k,v in values.items() if v} for branch,values in effects.items()}
    varying=0
    for e in effects.values():
        for p in e.values():
            if p!=mix*(p[-1]/mix[-1]):varying+=1
    log('PASS all source rows, normalized branches', 'irrational source entries' if field else 'varying source entries',varying)
    reach=set()
    counts=Counter()
    peak=Counter()
    total=Counter()
    reps=0
    for h,tables in zip(windows,t6,strict=True):
        multiplicity=math.factorial(5)//math.prod(math.factorial(k) for k in Counter(h).values())
        counts[6]+=5*multiplicity
        for t in alph:
            mu=Counter()
            for (a,i),v in tables.items():
                if a in (-1,t):mu[i]+=v
            assert sum(mu.values())==1 and min(mu.values())>0
            reach.update(mu)
            h6=tuple(sorted((*h,t)))
            accum=Counter()
            for i,v in mu.items():
                for k,r in mid_observed[i].items():accum[k]+=v*r
            assert accum==target(h6)[0]
            assert sum(v*m7[i]for i,v in mu.items())==target(h6)[1]
            counts[7]+=5*multiplicity
            for b in alph:
                h7=tuple(sorted((*h6,b)))
                exact,possible=target(h7)
                actual=defaultdict(P)
                for i,v in mu.items():
                    for c in (-1,b):
                        for key,poly in effects.get((i,c),{}).items():
                            actual[key]+=poly*v
                prep=[actual.pop((-2,-1,j),ZERO) for j in range(9)]
                observed={k:v for k,v in actual.items() if v}
                expected={(c,j,0):mix*x for (c,j),x in exact.items()}
                assert observed==expected,(h,t,b,'wrong final distribution')
                # Require the full coefficient vector of each corner to be
                # precisely the desired multiple of the common denominator.
                for a,e in corners:
                    expected6=deficit6(h6,t,b,a,e-4)
                    assert evalv(prep,a,e)==mix*(possible-F(expected6,2016)),(h,t,b,a,e)
                    total[a,e]+=expected6*multiplicity
                    peak[a,e]=max(peak[a,e],expected6)
                counts[8]+=5*multiplicity
                reps+=1
    assert reach==set(range(179)) and reps==3150
    assert {k:5**k for k in range(6,9)}==counts
    assert len(peak)==len(total)==16
    assert {F(x,2016)for x in peak.values()}=={F(17,252)}
    assert {F(x,2016*5**7)for x in total.values()}=={F(48,15625)}
    log('PASS zero prior deficits at every one of 126 and 630 representatives')
    log('PASS exact identities at stops 6,7,8, minimum reads and all deficits',dict(counts))
    log('PASS',reps,'prefixes, 16 corners, widths 126,179,188, mean 48/15625, peak 17/252')


def main():
    assert __debug__
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data',type=Path,nargs='?',default=Path(__file__).resolve().parents[1])
    parser.add_argument('--exports',action='store_true',help='also compare stored endpoint tables')
    parser.add_argument('--only',nargs='+',choices=list(FAMILIES),help='explicit subset')
    parser.add_argument('--machine',type=Path,help='explicit comparison to machine179.json')
    args=parser.parse_args()
    log('Python',sys.version.replace('\n',' '),'system',sys.platform,
        __import__('platform').machine() if hasattr(os,'uname') else '', 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a') if hasattr(os,'nice')else 'n/a')
    log('Checker SHA256',sha256(Path(__file__).read_bytes()).hexdigest())
    log('Expected canonical machine179 layer zero SHA256',LAYER0_HASH)
    ref=load(args.machine)['layers'][0] if args.machine else None
    if ref is not None:assert canonical_hash(ref)==LAYER0_HASH
    selected=args.only or list(FAMILIES)
    for name in selected:
        start=time.monotonic()
        prefix_checks(*certify(name,args.data,ref,args.exports))
        log('PASS',name,'elapsed seconds',round(time.monotonic()-start,3))
        # Clear caches which would otherwise retain earlier certificates.
        for f in (Signs.status,Signs.primitive_status,Control.transform,Control.good,addp,mulp,divp):f.cache_clear()
    log('PASS',','.join(selected),'width 188, slice price 14, product price 22, Lp=L=2/D, Lq=3/(150-4d)')

if __name__=='__main__':
    main()
