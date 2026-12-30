"""Audit of the joint 180 bound. Python 3.11+, no project imports, no primal witness.
Run nice -n 15 python3 -IBS audit.py in this directory."""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, permutations, product
from math import gcd,lcm
from pathlib import Path
import json,sys,platform,os
if not __debug__: raise RuntimeError("Enable assertions")
print(sys.version, platform.platform(), 'nice',os.nice(0) if hasattr(os,'nice') else None)
root=Path(__file__).resolve().parents[2]
def pairs(items):
    assert len(items)==len(dict(items))
    return dict(items)
def get(name):
    data=(root/name).read_bytes()
    print(name,sha256(data).hexdigest())
    return json.loads(data,object_pairs_hook=pairs)
mu0=get('exact/data/machine179.json')['layers'][0]
lam=get('constrained/mean-face.json')
ds=lcm(*(Q(v).denominator for v in lam.values()))
lam={int(k):int(Q(v)*ds) for k,v in lam.items()}
assert len(lam)==1360
A=tuple(range(5)); I=A[1:]
def w(*a):return tuple(sorted(a))
freq=Counter(w(*x) for x in product(A,repeat=5))
Y=sorted(freq); X=sorted({w(*x) for x in product(A,repeat=4)})
U={i:tuple(j for j in A if j!=i) for i in A}
K=dict(zip(I,(44,33,26,20)))
q={i:w(0,*U[i]) for i in I}
def d(i,j):return w(0,0,i,j)
def V(i,j):return d(*(set(I)-{i,j}))
D={d(i,j) for i,j in choose(I,2)}
T={(0,0,0,j) for j in I}
def B(i):return K[i],i
def n(i,j):return w(i,i,*(set(I)-{i,j}))
def a(i,t):return w(0,i,i,t)
X30={v for v in X if len(set(v))==3}
assert len(X30)==30 and len(D)==6
@cache
def law(z):
    # All position selections, followed by forced common skip. Use old parts,
    # including for free reads, and determine the upper bound by intersections.
    demand=[Counter(w(*t) for t in choose((*z,c),5)) for c in A]
    skip=demand[0].copy()
    for h in demand[1:]: skip &= h
    read={}
    for c,h in enumerate(demand):
        for y,count in (h-skip).items():
            v=list(y);v.remove(c)
            read[c,tuple(v)]=count
    need={(-1,y):t for y,t in skip.items()}
    for v in X:
        for c in A:
            if (c,v) in read:need[c,v]=read[c,v]
    return need,sum(min(read.get((c,v),0) for c in A) for v in X)
def middle_supp(z):return {y for c,y in law(z)[0] if c==-1}
# All row variables for the LP are real. Multiply every LP row and cost by 112,
# so a factor 6 mu becomes integral (672 mu). Column order decodes the dual.
scale=112
groups=Counter();past={};columns=[set() for _ in range(179)];ms={}
for x,row in zip(Y,mu0,strict=True):
    for a0 in A:
        raw=Counter()
        for m in (row['next_skip'],row['next_read'][a0]):
            for k,t in m.items():raw[int(k)]+=Q(t)*672
        assert min(raw.values())>0 and sum(raw.values())==672 and all(int(t)==t for t in raw.values())
        mu=tuple(sorted((k,int(v)) for k,v in raw.items()));z=w(*x,a0)
        past[z,mu]=None
        if x==A and a0==0: testmu=dict(mu)
        for k,r in mu:
            columns[k].add((x,a0,r))
            ms[k]=ms.get(k,middle_supp(z)) & middle_supp(z)
        for b in A:groups[b,w(*z,b),mu]+=freq[x]
assert len(groups)==1070 and sum(groups.values())==5**7 and len(ms)==179
for i in I:
    assert ms[K[i]]=={q[i]} and {k for k in testmu if q[i] in ms[k]}=={K[i]}
    assert testmu[K[i]]==82 and law(w(*A,0))[0][-1,q[i]]==1
    assert Q(56*672,21*testmu[K[i]])==Q(896,41)
print('PASS seventh-step skip forcing by intersection of the actual symbolwise minima')
support={}
for b,z,mu in groups:
    tags=set(law(z)[0])
    for s,r in mu:
        for t in (-1,b): support[s,t]=support.get((s,t),tags)&tags
assert len(support)==179*6
names=[(s,) for s in range(179)]; keys=defaultdict(list)
for ab,tags in sorted(support.items()):
    for c,v in sorted(tags):
        keys[ab].append(len(names));names.append((*ab,c,v))
    for v in X:
        if all((c,v) in tags for c in A):
            keys[ab].append(len(names));names.append((*ab,-2,v))
peak=len(names);names.append(())
idx={x:i for i,x in enumerate(names)}
assert len(idx)==len(names)==39177
# Permute fixed mu columns. No assumed symmetry of a feasible solution.
signature={frozenset(s):j for j,s in enumerate(columns)}
assert len(signature)==179
maps=[]
for p0 in permutations(I):
    p=(0,*p0)
    words={v:w(*(p[c] for c in v)) for v in Y+X}
    sigma=[signature[frozenset((words[x],p[c],r) for x,c,r in s)] for s in columns]
    pi=[*sigma]
    for s,b,c,v in names[179:peak]:
        pi.append(idx[sigma[s],p[b] if b>=0 else b,p[c] if c>=0 else c,words[v]])
    pi.append(peak);assert len(set(pi))==39177
    maps.append(pi)
orbit=list(map(min,zip(*maps,strict=True)))
assert len(set(orbit))==2506
rows=set(); eqs=[]; dual=[]; ids={}
def record(x,rhs,kind='eq'):
    # kind marks equality, bounded preparation or upper bound only.
    row=(kind,rhs,frozenset(x.items())); rows.add(row)
    if kind=='eq':eqs.append((x,rhs))
    z=Counter()
    for j,t in x.items():z[orbit[j]]+=t
    sig=kind,rhs,frozenset((j,t) for j,t in z.items() if t)
    if sig in ids:return
    key=ids[sig]=len(ids)
    if key in lam:
        f=lam[key]
        assert f<0 or kind!='peak'
        edge=rhs if f<0 or kind=='eq' else 0
        dual.append((row,f,edge))
for z,mu in past:
    count=sum(v for (c,y),v in law(z)[0].items() if c==-1)
    record(dict(mu),scale*16*count)
for (s,b),xs in keys.items():
    for c in A:
        r={j:scale for j in xs if names[j][2] in (-1,-2,c)}
        r[s]=-scale if b<0 else scale
        record(r,0 if b<0 else 56*scale)
offset=0;obj=Counter()
for (b,z,mu),mult in groups.items():
    lhs=defaultdict(dict);prep={}; target,best=law(z)
    for s,m in mu:
        for t in (-1,b):
            for j in keys[s,t]:
                c,v=names[j][2:]
                if c==-2:
                    prep[j]=m
                    for a0 in A:lhs[a0,v][j]=m
                else:lhs[c,v][j]=m
    assert lhs.keys()==target.keys()
    for tag,num in target.items():record(lhs[tag],672*num)
    record(prep,672*best,'prep')
    neg={j:-m for j,m in prep.items()};neg[peak]=-scale
    record(neg,-672*best,'peak')
    for j,m in prep.items():obj[j]-=m*mult
    offset+=672*best*mult
assert len(eqs)==57799 and offset==15524250*scale
assert len(ids)==3508 and len(dual)==1360
# Expand the sparse dual on the full LP. Each translated constraint must exist.
residual=[24*ds*obj[j] for j in range(len(names))]
for pi in maps:
    for (kind,rhs,vec),f,edge in dual:
        rr=frozenset((pi[j],n0) for j,n0 in vec)
        assert (kind,rhs,rr) in rows
        for j,n0 in rr: residual[j]-=f*n0
val=Q(sum(f*edge for row,f,edge in dual),ds)
assert (val+offset)/(scale*336*5**7)==Q(48,15625)
assert min(residual)>=0 and sum(t>0 for t in residual)==28318
print('PASS reconstructed full LP and all 24 x 1360 translated dual rows, 28318 forced zeros')
del rows,ids,maps,dual
# Integer elimination with independently chosen column order, no numerical cutoff.
const=-1
def primitive(row):
    g=gcd(*row.values())
    if g>1:return {j:t//g for j,t in row.items()}
    return row
def combine(*terms):
    out=Counter()
    for factor,vec in terms:
        for k,t in vec.items():out[k]+=factor*t
    return {k:x for k,x in out.items() if x}
def trim(x,y):
    r={j:t for j,t in x.items() if not residual[j]}
    if y:r[const]=-y
    return primitive(r)
eqs=[trim(x,y) for x,y in eqs]
freqcol=Counter(j for row in eqs for j in row)
basis={};order={}
def reduce(v):
    while True:
        j=min((k for k in v if k in basis),key=order.__getitem__,default=None)
        if j is None:return v
        u=basis[j]; a0,b0=u[j],v[j]
        v=primitive(combine((a0,v),(-b0,u)))
for row in sorted(eqs,key=lambda row:(len(row),-max(row,default=-1))):
    v=reduce(row)
    if v:
        j=min((j for j in v if j>=0),key=lambda j:(freqcol[j],-j))
        basis[j]=v;order[j]=len(basis)
assert len(basis)==9024
del eqs
by=defaultdict(set)
for j in range(179,peak):
    if not residual[j] and reduce({j:1}):
        s,t,c,v=names[j];by[s,t].add((c,v))
def puretag(p):return p[0]==-2 or p[0]==-1 and p[1]!=A
pure={ab for ab,rr in by.items() if all(map(puretag,rr))}
assert len(by)==1049 and len(pure)==926
print('PASS original augmented rank 9024, 1049 possible nonzero branches, 926 structurally pure')
def eq(*terms):
    v=combine(*terms)
    scale=lcm(*(x.denominator for x in v.values()))
    rem=reduce({j:int(scale*x) for j,x in v.items()})
    assert not rem,rem
one={const:1}
def cell(ab,c,y):
    if (c,y) not in by[ab]:return {}
    return {idx[(*ab,c,y)]:1}
def S(ab,y):return cell(ab,-1,y)
def P(ab,v):return cell(ab,-2,v)
def F(ab,c,v):return cell(ab,c,v)
def sp(ab):return {(c,v) for c,v in by[ab] if c<0}
def coord(ab,c):return {v for a0,v in by[ab] if a0==c}
def total(ab,c,part=None):
    if part is None:part=coord(ab,c)
    return combine(*((1,F(ab,c,v)) for v in part))
@cache
def delta(ab,v):
    # Directly enumerate all deletions, with multiplicity.
    result={k:3 for k in P(ab,v)}
    for y in coord(ab,-1):
        times=sum(y[:k]+y[k+1:]==v for k in range(5))
        if times:result.update({k:-times for k in S(ab,y)})
    return result
def proj(branches):
    assert all(ab in pure for (_,ab) in branches)
    out={}
    for v in X30:
        x=combine(*((wt,delta(ab,v)) for wt,ab in branches))
        if x and reduce(x):out[v]=x
    return out
# Graph, using position counts even where repeated letters collapse.
rows={}; seen=set(); g0=set()
for b,z,mu in groups:
    touched={(s,t) for s,m in mu for t in (b,-1) if (s,t) in by}
    if not touched<=pure:continue
    g0.add((b,z,mu));seen|=touched
    assert len(set(z))<5
    sy=Counter(choose(z,5)); py=Counter(choose(z,4))
    need,best=law(z)
    assert {(c,v):k for (c,v),k in need.items() if c==-1}=={(-1,v):k for v,k in sy.items()}
    for c in A:
        assert {v:k for (r,v),k in need.items() if r==c}==py
    for v in X:
        assert 3*py[v]==sum((1+v.count(c))*sy[w(*v,c)] for c in A)
    rows[z]=(sy,py)
assert len(g0)==911 and len(seen)==890 and len(rows)==315
assert set(rows)=={w(*z) for z in product(A,repeat=7) if len(set(z))<5}
def rankmod(rs,p=101):
    # A full rank modulo p proves full rank over R by integral minors.
    piv={}
    for row in rs:
        z={k:t%p for k,t in row.items() if t%p}
        while z:
            k=min(z)
            if k not in piv:
                inv=pow(z[k],-1,p)
                piv[k]={i:v*inv%p for i,v in z.items()}
                break
            c=z[k]
            for i,v in piv[k].items():
                t=(z.get(i,0)-c*v)%p
                if t:z[i]=t
                else:z.pop(i,None)
    return len(piv)
assert rankmod(sy for sy,py in rows.values())==125
star={j:{V(i,j) for i in I if i!=j} for j in I}
checked=0
for j in I:
    outside={ab for ab in pure-seen if q[j] in coord(ab,-1)}
    assert outside=={(K[j],i) for i in I if i!=j}|{(K[j]+1,-1)}
    for k in I:
        if k==j:continue
        assert rankmod(s for s,p in rows.values() if q[j] not in s or q[k] not in s)==125
        assert all(q[k] not in coord(ab,-1) for ab in outside)
        checked+=1
    for v in D-star[j]:
        assert rankmod(s for s,p in rows.values() if q[j] not in s or v not in p)==125
        assert all(v not in coord(ab,-2) for ab in outside)
        checked+=1
    for i,x in permutations(set(I)-{j},2):
        y=w(0,0,i,i,x)
        assert rankmod(s for s,p in rows.values() if q[j] not in s or y not in s)==125
        assert {ab for ab in outside if y in coord(ab,-1)}=={(K[j],i)}
        checked+=1
assert checked==48
purs=[]
for ab in pure:
    if by[ab]<={(-2,u) for u in U.values()}:
        row={}
        for _,v in by[ab]:
            # Standard normalization tested directly in the unscaled variables.
            coeff=[m for m in (1,4) if not reduce(combine((5,P(ab,v)),(-56*m,one)))]
            assert len(coeff)==1;row[v]=coeff[0]
        purs.append(row)
assert len(purs)==20 and rankmod(purs)==5
print('PASS 911 groups, 890 branches, 315 incomplete histograms, 48 ranks 125 mod 101, 20 rows of rank 5')
# Block rows. M,N are names local to this proof, distinct from flex exceptions.
MT=[[0]*5,[0,0,65,62,60],[0,88,0,71,69],[0,92,79,0,73],[0,94,81,76,0]]
NT={1:(133,170),2:(135,174),3:(137,176),4:(139,177)}
RT={1:153,2:113,3:110,4:108}
C={}
for i in I:
    J=set(I)-{i}
    for j in set(A)-{i}:
        s,t=NT[i] if j==0 else (MT[i][j],MT[i][j]+1)
        assert {(s,-1),(t,-1)}<=seen
        Z=proj([(56,(s,-1)),(41,(t,-1))])
        assert set(Z)==({n(i,k) for k in J} if j==0 else {n(i,j)}|{a(i,x) for x in J-{j}})
        for u in set(U[j])-{i}:
            v=w(i,*(set(U[j])-{u}))
            x,y=[Z[r] for r in Z if r!=v]
            z=Z[v]
            b0=S((t,j),w(i,*U[j]));b1=P((t,j),U[j]);b2=P((t,u),v)
            eq((1,x),(1,y),(-168,one),(-205,b0),(-123,b1),(-123,b2))
            eq((2,x),(2,y),(-1,z),(-369,b0),(-246,b1),(-369,b2))
    for j in J:
        s=K[j];R=RT[j];y=w(i,*U[j]);e=V(i,j)
        assert {(s+t,i) for t in (3,4,5)}<=seen
        f=proj([(-1,(s+t,i)) for t in (3,4,5)])
        assert set(f)=={n(i,j)}|{a(i,x) for x in J-{j}}
        tau=f[n(i,j)]
        eq((1,tau),*((-1,S((s+t,i),y)) for t in (3,4,5)))
        for x,l in permutations(J-{j}):
            ps=combine(*((1,P((s+t,i),a(i,x))) for t in (3,4,5)))
            eq((1,f[a(i,x)]),(-1,tau),(3,ps))
            eq((45,tau),(45,ps),(-896,one),(-246,P((s,i),a(i,l))),
                (-276,P((s+1,i),a(i,l))),(-552,P((s+1,i),e)),(-552,P((s+1,i),U[j])),
                (-552,P((s+1,x),d(i,l))),(-552,P((s+1,l),d(i,x))),
                (-552,S((s+1,j),q[j])),(-15,S((R,i),y)),
                (-15,P((R,i),a(i,x))),(-30,P((R,i),a(i,l))))
        # C stores 336 C from the report.
        c=C[i,j]=proj([(-41,(s,i)),(-15,(s+2,i))])
        assert set(c)==set(f)|star[j]
        eq((1,c[n(i,j)]),(-336,one))
        eq((1,c[e]),(-41,S((s,i),q[j])))
        eq((1,c[e]),(41,S(B(i),q[j])),(-336,one))
        assert not P((s,i),e)
        allowed_skip={q[j],*(w(0,0,i,i,x) for x in J-{j})}
        assert coord((s,i),-1)&{w(*v,t) for v in D for t in A}==allowed_skip
        assert coord((s,i),-2)&D==star[j]-{e}
    for x in J:
        eq(*((1,C[i,j][a(i,x)]) for j in J-{x}),(-336,one))
    eq(*((1,C[i,j][V(i,j)]) for j in J),(560,one),(-41,{K[i]:1}),
       *((-41,P(B(i),d(i,j))) for j in J))
    assert sp(B(i))=={(-1,A)}|{(-1,q[j]) for j in J}|{(-2,d(i,j)) for j in J}
    for v in X30-D:assert not delta(B(i),v)
    for v in D:
        eq((41,delta(B(i),v)),(336,one),*((-1,C[i,j].get(v,{})) for j in J))
H=(75,0)
assert sp(H)=={(-1,v) for v in q.values()}|{(-2,v) for v in D}
for c,v in sp(H):eq((1,cell(H,c,v)),(-3,one))
for v in X30-D:assert not delta(H,v)
for v in D:eq((1,delta(H,v)),(-3,one))
print('PASS all C,F,M,N assumptions, F/M/N coverage, H, B, 24 coupled d identities and all 12 edge identities')
# Recheck external counts in their relevant projections. F uses literal old words.
M={i:(K[i],-1) for i in I}; N={i:(K[i],0) for i in I}
Pstar={i:(K[i]+1,0) for i in I}
Qb={i:(K[i]+1,i) for i in I}; R={i:(K[i]+1,1+i%4) for i in I}
E={i:(75,i) for i in I}; DD={i:(132+2*i,-1) for i in I}
exc={*M.values(),*N.values(),*((K[i]+1,b) for i in I for b in A)}
def diagonals(ab):return {c for c in A if U[c] in coord(ab,c)}
ordinary=set(by)-pure-exc
diag={ab for ab in ordinary if diagonals(ab)}
off=ordinary-diag
assert (len(exc),len(ordinary),len(diag),len(off))==(28,95,8,87)
assert all(coord(ab,c)<=set(U.values()) for ab in ordinary for c in A)
assert all(coord(ab,0)=={U[0]} and not S(ab,A) for ab in diag)
m=Q(224,123);r=Q(112,69);x={}
for i in I:
    j=1+i%4
    eq((1,F(M[i],j,U[i])),(-m,one))
    eq((1,F(Pstar[i],j,U[i])),(-r,one))
    eq((1,total(N[i],j,T)),(-m,one))
    eq((1,F(R[i],i,U[i])),(-r,one))
    eq((1,F(Qb[i],i,U[i])),(-3*r/4,one))
    assert coord(M[i],i)<=D and coord(Pstar[i],i)<=T
    assert coord(N[i],i)==coord(R[i],i)=={U[i]}
    assert all(diagonals(ab)=={i} and U[0] not in coord(ab,0) for ab in (N[i],R[i],Qb[i]))
    assert not diagonals(M[i]) and not diagonals(Pstar[i])
    assert not coord(Qb[i],i)&D and U[i] not in coord(Qb[i],0)
    for c in A:
        assert coord(M[i],c)<={U[i],*(V(i,l) for l in I if l not in (c,i))}
        assert coord(Pstar[i],c)<={U[i]}|T
        assert not T&(coord(Qb[i],c)|coord(R[i],c))
        assert not (coord(Qb[i],c)&D)-{V(i,t) for t in I if t!=i}
    for l in I:
        if i==l:continue
        v=V(i,l)
        # Intersections relevant to disjointness and the exceptional graph.
        assert not coord(M[i],i)&coord(M[l],i)
        assert not coord(M[i],i)&coord(Pstar[l],i)
        assert coord(M[l],l)&coord(Qb[i],l)<={v}
        assert all(v not in coord(M[t],l) and v not in coord(Qb[t],l) for t in I if t not in (i,l))
        assert v not in coord(M[i],l)
        edge=tuple(sorted((i,l)))
        g=F(M[i],i,v)
        x.setdefault(edge,g)
        eq((1,g),(-1,x[edge]))
        for ab in (R[i],Qb[i]):eq((m,F(ab,l,v)),(-r,g))
eq(*((1,g) for g in x.values()),(-3*m,one))
eq(*((1,F(R[i],0,U[i])) for i in I),(-r,one))
def powerset(xs):
    for k in range(len(xs)+1):
        for s in choose(xs,k):yield set(s)
minextra={n:100 for n in range(4)}
for graph in powerset(list(x)):
    neigh={i:{j for j in I if tuple(sorted((i,j))) in graph} for i in I}
    if len(graph)<3 or not all(neigh.values()):continue
    for deferred in powerset(I):
        n0=len(deferred)
        if n0>=4:continue
        # Each deferred edge incidence needs a dedicated M generator.
        needed=sum(len(xs&deferred)+bool(xs-deferred) for xs in neigh.values())
        minextra[n0]=min(minextra[n0],needed-4)
        assert 12+needed+(4-n0)>=19
assert minextra=={0:0,1:0,2:1,3:2}
print('PASS 19 exceptional, independent support intersections and graph counts',minextra)
for i,s in zip(I,(119,129,132,141),strict=True):
    assert (s,i) in diag
    for j in I:eq((1,F((s,i),j,U[j])),(-Q(4,9)*(i!=j),one))
base={*DD.values(),*E.values(),(22,4),(75,-1)}
assert len(base)==10 and base|{H,*map(B,I)}<=off
assert all(not delta(ab,v) for ab in base for v in D)
for ab,g,s in [((22,4),Q(56,5),Q(56,5)),((75,-1),3,12)]:
    eq((1,S(ab,A)),(-s,one))
    for c in A:
        for j in A:eq((1,F(ab,c,U[j])),(-g*(j!=c),one))
for i in I:
    assert not S(E[i],A) and not S(DD[i],A)
    eq((1,F(E[i],i,U[0])),(-Q(23,56),F(Qb[i],i,U[0])),(-Q(1,2),one))
    eq((Q(41,112),S(B(i),A)),(-Q(9,2),one))
    for c in A:
        assert not F(E[i],c,U[i]) and not F(DD[i],c,U[i])
        eq((1,total(E[i],c)),(-2,one))
        eq((1,total(DD[i],c)),(-Q(4,3),one))
        eq((Q(41,112),total(B(i),c)),(-2,one))
        for j in A:
            e=F(E[i],c,U[j])
            if c!=i:eq((Q(3,4),e),(Q(9,8),F(DD[i],c,U[j])),(-int(j not in (c,i)),one))
            if c==j:continue
            val=((1,e),(Q(41,112),F(B(i),c,U[j])))
            if not c:eq(*val,(-Q(5,6),one),(-Q(2,3)/r,F(R[j],0,U[j])))
            else:eq(*val,(-Q(5,6) if j else -Q(3,2),one))
print('PASS 4 diagonal, ten base branches without d-coordinate support, all off-diagonal 6/7 premises')
# Uniform choice of the three stars used for the last contradiction (m=149).
done=0
for L in powerset(I):
    def arrow(i,j):return i!=j and (i in L or j not in L)
    for d0 in (L or set(I)):
        assert all(arrow(d0,i) for i in set(I)-{d0})
        choices=[(a0,b0,c0) for a0,b0,c0 in permutations(set(I)-{d0}) if arrow(a0,b0) and arrow(b0,a0)]
        assert choices
        for a0,b0,c0 in choices:
            for j in (a0,b0,c0):
                assert star[j]&{V(i,d0) for i in set(I)-{d0}}=={V(j,d0)}
            assert V(a0,b0) not in star[c0]
        done+=1
print('PASS all 16 sets J,',done,'valid choices of d, mutual pair always exists')
print('PASS finite premises. The real rank argument and nonnegative factorization proof are analytic.')
# Extra premise used to drop the seventh-step answer law: in the bare system
# only the sum, over all ordered pairs, needs to be bounded from below.
eq(*((1,C[i,j][V(i,j)]) for i,j in permutations(I,2)),(-1344,one),
   *((-41,P(B(i),d(i,j))) for i,j in permutations(I,2)))
print('PASS total g = 4 + (41/336) sum of directed P(B_i,00ij), before any extra k constraint')
for centers in powerset(I):
    if len(centers)>2:continue
    for ranks4 in powerset(I):
        if len(ranks4)<len(centers)+2:continue
        missed=[(i,j) for i,j in choose(ranks4,2) if i not in centers and j not in centers]
        assert missed
        for i,j in missed:
            assert all(V(i,j) not in star[l] for l in centers)
print('PASS edge coverage in rank-four subsets, including cases with no nonzero star')
