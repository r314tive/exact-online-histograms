"""Fresh finite reconstruction for the proposed 184+eta proof.
Usage: python3 -IBS verify.py
Reads only machine179.json and mean-face.json. No other code imported.
"""
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations as choose, combinations_with_replacement as cwr, permutations, product
from fractions import Fraction as Q
import hashlib, json, os, sys, platform, math
from functools import cache
if not __debug__: raise SystemExit('enable assertions')
print(sys.version, platform.platform(), 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
data=Path(__file__).resolve().parents[2]
def nodup(items):
    assert len(items)==len(dict(items))
    return dict(items)
def get(f):
    b=(data/f).read_bytes()
    print(f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
    return json.loads(b,object_pairs_hook=nodup)
machine=get('exact/data/machine179.json')
prices={int(k):Q(v) for k,v in get('constrained/mean-face.json').items()}
assert machine['k']==5 and len(prices)==1360
A='01234'; I=A[1:]; S='s'; P='p'; J0='*'
K=dict(zip(I,[44,33,26,20]))
def word(*args):return ''.join(sorted(''.join(args)))
def words(n):return [''.join(v) for v in cwr(A,n)]
Y,X=words(5),words(4)
U={a:A.replace(a,'') for a in A}
q={a:'0'+U[a] for a in I}
def y(i,j):return word(i,U[j])
def n(i,j):return word(i,I.replace(j,''))
def a(i,t):return word('0',i,i,t)
def old(i,j):return word('00',i,j)
def edge(i,j):return '00'+I.replace(i,'').replace(j,'')
D={old(*s) for s in choose(I,2)}
X3={x for x in X if len(set(x))==3}
star={i:{edge(i,j) for j in I if i!=j} for i in I}
tuples=list(permutations(I)); pairs=list(permutations(I,2))
# Branch law built by the binomial formula in width.tex.
@cache
def law(z):
    def multiplicity(w):return math.prod(math.comb(z.count(c),w.count(c)) for c in set(w))
    phi=min(multiplicity(u) for u in U.values())
    # The supplied dual numbers its skip constraints in first-occurrence
    # order for position subsets on z0. This sets only the serialization.
    order=dict.fromkeys(word(*r) for r in choose(z+'0',5))
    target={(S,w):m for w in order if (m:=multiplicity(w)+phi*(w==A))}
    for v in X:
        for c in A:
            m=multiplicity(v)-phi*(v==U[c])
            assert m>=0
            if m:target[c,v]=m
    assert sum(m for (c,w),m in target.items() if c==S)==math.comb(len(z),5)+phi
    for c in A:
        assert sum(m for (t,w),m in target.items() if t in (c,S))==math.comb(len(z)+1,5)
    return target, math.comb(len(z),4)-5*phi
def branches(b,mu):return {(s,x):m for s,m in mu for x in (J0,b)}
laws={}; six={}; seven=Counter(); avail={}; skip7={}; signatures=[{} for s in range(179)]
for w,L in zip(Y,machine['layers'][0], strict=True):
    mult=120//math.prod(math.factorial(w.count(c)) for c in A)
    for t in A:
        z=word(w,t)
        p=Counter()
        for dct in (L['next_read'][int(t)], L['next_skip']):
            for j,r in dct.items():
                m=Q(r)*672
                assert m>0 and m.denominator==1
                p[int(j)]+=int(m)
        assert sum(p.values())==672
        mu=laws[w,t]=tuple(sorted(p.items()))
        six[z,mu]=None
        for s,m in mu:
            signatures[s][w,t]=m
            ok={v for c,v in law(z)[0] if c==S}
            skip7[s]=ok&skip7.get(s,ok)
        for b in A:
            zz=word(z,b)
            seven[b,zz,mu]+=mult
            ok=set(law(zz)[0])
            for br in branches(b,mu):avail[br]=ok&avail.get(br,ok)
assert len(laws)==630 and len(seven)==1070 and sum(seven.values())==5**7 and len(avail)==1074
for i in I:
    assert skip7[K[i]]=={q[i]}
    src=[(s,m) for s,m in laws[A,'0'] if q[i] in skip7[s]]
    assert src==[(K[i],82)] and law('0'+A)[0][S,q[i]]==1
    assert Q(56*672,21*82)==Q(896,41)
print('six-letter laws',len(laws),'seventh groups',len(seven),'forced k_i = 896/41 via unique q_i',flush=True)
# Physical coordinates are branch, tag, word. Three adjacent transpositions
# generate all renamings of I. Prove invariance under each one before
# using the dual on orbits. No assumption of equal primal variables.
coords=[(s,'','') for s in range(179)]
for br in sorted(avail):
    vv=avail[br]
    vv.update((P,v) for v in X if all((c,v) in vv for c in A))
    coords.extend((br,t,w)for t,w in sorted(vv))
peak=len(coords);coords.append(('', '', ''))
idx={v:k for k,v in enumerate(coords)}
assert len(idx)==len(coords)==39177
parents=list(range(len(coords)))
def root(i):
    while parents[i]!=i:
        parents[i]=parents[parents[i]]
        i=parents[i]
    return i
def union(i,j):
    i,j=root(i),root(j)
    parents[max(i,j)]=min(i,j)
skeys={frozenset(x.items()):s for s,x in enumerate(signatures)}
assert len(skeys)==179
actions=[]
for l,r in zip(I,I[1:]):
    sw={l:r,r:l}
    def tr(s):return word(*(sw.get(c,c) for c in s))
    st=[skeys[frozenset(((tr(w),tr(b)),m) for (w,b),m in row.items())] for row in signatures]
    perm=st[:]
    for (s,b),t,w in coords[179:peak]:
        perm.append(idx[(st[s],tr(b)),tr(t),tr(w)])
    perm.append(peak)
    assert all(perm[perm[k]]==k for k in range(len(perm)))
    for k,j in enumerate(perm):union(k,j)
    actions.append(perm)
orbit=list(map(root,range(len(coords))))
assert len(set(orbit))==2506
# Integer system in units 112 times the d-equations. All equalities are
# retained physically, including duplicates. The witness indexes distinct
# projected constraint rows only.
full=[]; compressed={}; linear=Counter(); base=0
def register(d,v,sense='='):
    full.append((d,v,sense))
    z=Counter()
    for i,m in d.items():z[orbit[i]]+=m
    key=(tuple(sorted(z.items())),v,sense)
    if key not in compressed:compressed[key]=len(compressed)
for z,mu in six:
    sk=sum(m for (c,v),m in law(z)[0].items() if c==S)
    register(dict(mu),112*16*sk)
for br in sorted(avail):
    for c in A:
        sign=-1 if br[1]==J0 else 1
        d={idx[br,t,w]:112 for t,w in avail[br] if t in (c,S,P)}
        d[br[0]]=112*sign
        register(d,112*56*(sign==1))
cost={}
for (b,z,mu),weight in seven.items():
    terms=defaultdict(dict); prep={}
    target,best=law(z)
    for br,m in branches(b,mu).items():
        for t,w in avail[br]:
            k=idx[br,t,w]
            if t==P:
                prep[k]=m
                linear[k]-=m*weight
            for c in (A if t==P else (t,)):terms[c,w][k]=m
    assert terms.keys()==target.keys()
    for key,v in target.items():register(terms[key],672*v)
    register(prep,672*best,'box')
    register({peak:-112,**{j:-m for j,m in prep.items()}},-672*best,'<=')
    cost[b,z,mu]=(best,prep)
    base+=672*best*weight
assert (len(full),len(compressed),base)==(59939,3508,112*15524250)
rows=Counter((tuple(sorted(x.items())),v,f) for x,v,f in full)
for perm in actions:
    assert all(linear[k]==linear[j] for k,j in enumerate(perm))
    image=Counter((tuple(sorted((perm[k],t) for k,t in x.items())),v,f) for x,v,f in full)
    assert image==rows
del rows,image,actions
reduced_cost=Counter()
for i,c in linear.items():reduced_cost[orbit[i]]+=c
bound=base
assert set(prices)<=set(range(len(compressed)))
for (d,v,sense),id0 in compressed.items():
    m=prices.get(id0,0)
    if not m:continue
    assert sense!='<=' or m<0
    if sense!='box' or m<0:bound+=m*v
    for k,t in d:reduced_cost[k]-=m*t
assert min(reduced_cost.values())>=0
forced={j for j,k in enumerate(orbit) if reduced_cost[k]>0}
assert len(forced)==28318 and bound/(112*336*5**7)==Q(48,15625)
print('dual on the three generators checked on all 59939 physical rows, 28318 forced zeros, mean',bound/(112*336*5**7),flush=True)
# Fraction-free echelon reduction in the original coordinates. The constant
# column has ID -1. Process shortest rows first and pick a rare pivot.
raw=[]
for d,v,f in full:
    if f=='=':raw.append({i:x for i,x in d.items() if i not in forced}|({-1:-v} if v else {}))
assert len(raw)==57799
del full,compressed
multiplicity=Counter(j for row in raw for j in row)
stage={};matrix={}
for d in sorted(raw,key=len):
    d=d.copy()
    while d:
        hits=[k for k in d if k in stage]
        if not hits:break
        j=min(hits,key=stage.get)
        m=d[j];piv=matrix[j];t=piv[j]
        g=math.gcd(m,t)
        m//=g;t//=g
        if t!=1:d={k:x*t for k,x in d.items()}
        for k,r in piv.items():
            v=d.get(k,0)-m*r
            if v:d[k]=v
            else:d.pop(k,None)
        if d:
            g=math.gcd(*d.values())
            if g>1:d={k:x//g for k,x in d.items()}
    if not d:continue
    j=min((k for k in d if k>=0),key=lambda k:(multiplicity[k],k))
    stage[j]=len(matrix)
    matrix[j]=d
assert len(matrix)==9024
def sumrows(parts):
    out={}
    for m,d in parts:
        for i,x in d.items():
            t=out.get(i,0)+x*m
            if t:out[i]=t
            else:out.pop(i,None)
    return out
var={k:({k:1} if k not in forced else {}) for k in range(-1,len(coords)) if k not in stage}
unit=var[-1]
for j,d in reversed(matrix.items()):
    var[j]=sumrows((Q(-r,d[j]),var[k]) for k,r in d.items() if j!=k)
assert all(not sumrows((v,var[k]) for k,v in d.items()) for d in raw)
support={br:{(t,w) for t,w in permitted if var[idx[br,t,w]]} for br,permitted in avail.items()}
support={br:sub for br,sub in support.items() if sub}
def cell(br,t,w):
    i=idx.get((br,t,w))
    return var[i] if i is not None else {}
def tags(br,t):return {w for (v,w) in support.get(br,()) if v==t}
def sp(br):return {(v,w) for v,w in support.get(br,()) if v in (S,P)}
def delta(br,v):
    return sumrows([(3,cell(br,P,v))]+[(-1-v.count(c),cell(br,S,word(v,c)))for c in A])
@cache
def footprint(br):
    return X3&(tags(br,P)|{v[:k]+v[k+1:] for v in tags(br,S) for k in range(5)})
def edges(br):return footprint(br)&D
def diag(br):return {c for c in A if U[c] in tags(br,c)}
pure={br for br in support if sp(br)==support[br] and A not in tags(br,S)}
special={(K[i],t) for i in I for t in (J0,'0')}|{(K[i]+1,c) for i in I for c in A}
ordinary=set(support)-special-pure
off={br for br in ordinary if not diag(br)}
assert (len(support),len(pure),len(special),len(ordinary),len(off))==(1049,926,28,95,87)
assert all(tags(br,c)<=set(U.values()) for br in ordinary for c in A)
assert all(tags(br,'0')=={U['0']} and A not in tags(br,S) for br in ordinary-off)
print('physical rank 9024, back-substituted all 57799 equations, branches 1049, pure 926, ordinary 95 = 87 + 8',flush=True)
# Pure branch selection, no access to any labelled realization.
def rank(vectors):
    basis={}
    for v in vectors:
        while v:
            j=max(v)
            if j not in basis:
                basis[j]={k:Q(r,v[j]) for k,r in v.items()}
                break
            v=sumrows([(1,v),(-v[j],basis[j])])
    return len(basis)
def fixed(v):return v.get(-1,0) if not v.keys()-{-1} else None
def check(*parts):
    residual=sumrows(parts)
    assert not residual,residual
assert all(fixed(var[K[i]]) is None for i in I)
print('all four individual k masses nonconstant under the physical equalities before individual seventh-stop forcing',flush=True)
def branchmass(k,z,mu):return set(branches(k,mu))&set(support)
pureg={g:branchmass(*g) for g in seven if branchmass(*g)<=pure}
agg={z:(Counter(''.join(z0) for z0 in choose(z,5)),Counter(''.join(z0) for z0 in choose(z,4))) for b,z,mu in pureg}
assert (len(pureg),len(set.union(*pureg.values())),len(agg))==(911,890,315)
assert set(agg)=={z for z in words(7) if len(set(z))<5}
for z,(sy,py) in agg.items():
    for v in X:assert 3*py[v]==sum((v.count(c)+1)*sy[word(v,c)] for c in A)
    assert law(z)[0]=={(S,w):m for w,m in sy.items()}|{(c,v):m for v,m in py.items() for c in A}
hist={z for z,(sy,py) in agg.items() if not any(y(i,j) in sy and word(i,i,x,x,l) in sy for i,j,x,l in tuples)}
sub={z for z in hist if len(D&agg[z][1].keys())<=1 or not ((X3-D)&agg[z][1].keys())}
def uniong(hh):return set.union(*(br for (b,z,mu),br in pureg.items() if z in hh))
assert (len(hist),len(sub),len(uniong(hist)),len(uniong(sub)))==(275,251,790,726)
assert sum(z in hist for b,z,mu in pureg)==775 and sum(z in hist for b,z,mu in seven)==815
assert rank(agg[z][0] for z in sorted(sub))==125
for (b,z,mu),entries in pureg.items():
    if z not in sub:continue
    sy,py=agg[z]
    assert all(footprint(br)<=py.keys() and tags(br,S)<=sy.keys() for br in entries)
    assert any(py.keys()&D<=star[i] for i in I)
    if len(py.keys()&D)<=1:assert not sy.keys()&set(q.values())
    else:assert not any(word('00',i,i,x) in sy for i,x in pairs)
prepared={br for br in pure if support[br]<={(P,w) for w in U.values()}}
pvec=[{v:fixed(cell(br,P,v)) for v in tags(br,P)} for br in prepared]
assert len(pvec)==20 and all(None not in row.values() for row in pvec) and rank(pvec)==5
MT={i:dict(zip(I,rr)) for i,rr in zip(I,[(0,65,62,60),(88,0,71,69),(92,79,0,73),(94,81,76,0)])}
NT=dict(zip(I,[(133,170),(135,174),(137,176),(139,177)]))
FMN={(K[j]+r,i) for i,j in pairs for r in (3,4,5)}|{(s,J0) for i in I for s in NT[i]}|{(MT[i][j]+r,J0) for i,j in pairs for r in (0,1)}
Cs={(K[j]+r,i) for i,j in pairs for r in (0,2)}
small=uniong(hist)|FMN|Cs|prepared
big=small|{br for br in pure if edges(br)}
assert small<=pure and len(small)==846 and len(big)==854
assert big-small=={(K[i]+1,J0) for i in I}|{(K[i]+2,'0')for i in I}
assert all(not edges(br) for br in FMN|prepared)
assert all(any(edges(br)<=star[t] for t in I) for br in big)
for br in big:
    for t in I:
        if q[t] in tags(br,S):assert edges(br)<=star[t] and tags(br,S)&set(q.values())=={q[t]}
print('aggregate graph 315 -> 275 -> 251, rank 125 over Q, prepared 20 rank 5, 846 -> 854 pure branches, all physical star restrictions',flush=True)
# Block certificates. Check signs of the F and M,N bounds by proving
# equality of their slacks to sums of original nonnegative coordinates.
def ps(br,w):return cell(br,P,w)
def sk(br,w):return cell(br,S,w)
def block(combo):
    return {v:r for v in X3 if (r:=sumrows((m,delta(br,v)) for m,br in combo))}
def B(i):return K[i],i
def E(i):return 75,i
def L(i,t):return 132+2*int(i),t
def Dt(i):return L(i,J0)
H=(75,'0'); J1=(22,'4'); J2=(75,J0)
Rt=dict(zip(I,(153,113,110,108)))
C={}; Mhat={}
for i in I:
    J=set(I)-{i}
    for j in set(A)-{i}:
        s,t=NT[i] if j=='0' else (MT[i][j],MT[i][j]+1)
        vals=block([(56,(s,J0)),(41,(t,J0))])
        Mhat[i,j]=vals
        assert vals.keys()=={word(i,U[j].replace(r,''))for r in set(U[j])-{i}}
        for r in set(U[j])-{i}:
            v=word(i,U[j].replace(r,''))
            left=[(1,rr) for key,rr in vals.items() if key!=v]
            witness=(sk((t,j),y(i,j)),ps((t,j),U[j]),ps((t,r),v))
            check(*left,(-168,unit),*zip((-205,-123,-123),witness))
            check(*left,*left,(-1,vals[v]),*zip((-369,-246,-369),witness))
    for j in J:
        s=K[j]
        rr=[(s+d,i) for d in (3,4,5)]
        f=block([(-1,br) for br in rr])
        f0=f[n(i,j)]
        assert f.keys()=={n(i,j)}|{a(i,x) for x in J-{j}}
        check((1,f0),*((-1,sk(br,y(i,j))) for br in rr))
        for x,l in permutations(J-{j}):
            ax=sumrows((1,ps(br,a(i,x))) for br in rr)
            check((1,f[a(i,x)]),(-1,f0),(3,ax))
            proof=[(246,ps((s,i),a(i,l))),(276,ps((s+1,i),a(i,l))),(552,ps((s+1,i),edge(i,j))),
                   (552,ps((s+1,i),U[j])),(552,ps((s+1,x),old(i,l))),(552,ps((s+1,l),old(i,x))),
                   (552,sk((s+1,j),q[j])),(15,sk((Rt[j],i),y(i,j))),(15,ps((Rt[j],i),a(i,x))),
                   (30,ps((Rt[j],i),a(i,l)))]
            check((-45,f0),(-45,ax),(896,unit),*proof)
        c=block([(-41,(s,i)),(-15,(s+2,i))])
        C[i,j]=c
        assert c.keys()==f.keys()|star[j] and fixed(c[n(i,j)])==336
        assert footprint((s,i))==f.keys()|star[j] and not edges((s+2,i))
        assert tags((s,i),S)<={y(i,j),q[j]}|{word('00',i,i,x) for x in J-{j}}
        assert not ps((s,i),edge(i,j)) and not ps(B(i),edge(i,j))
        check((1,c[edge(i,j)]),(-41,sk((s,i),q[j])))
        check((1,c[edge(i,j)]),(41,sk(B(i),q[j])),(-336,unit))
    for v in X3:
        tot=sumrows((1,C[i,j].get(v,{})) for j in J)
        if v in D:
            check((1,tot),(-336,unit),(-41,delta(B(i),v)))
        else:
            assert fixed(tot)==336*int(any(v in {n(i,j),a(i,j)}for j in J))
            check((1,tot),(-112,delta(E(i),v)))
    assert sp(B(i))=={(S,A)}|{(S,q[j])for j in J}|{(P,old(i,j))for j in J}
    assert footprint(B(i))<=D and not edges(E(i))
    check((41,var[K[i]]),(-1568,unit),*((41,sk(B(i),q[j])) for j in J),*((41,ps(B(i),old(i,j)))for j in J))
assert sp(H)=={(S,q[i])for i in I}|{(P,v)for v in D} and footprint(H)==D
assert all(fixed(delta(H,v))==3 for v in D)
assert all(fixed(cell(H,t,v))==3 for t,v in sp(H))
for i,x in pairs:
    v0=word('00',i,i,x)
    assert all(not sk(br,v0) for br in FMN|{H,*map(B,I),*map(E,I)})
    assert all(not sk((K[j],t),v0) for t,j in pairs if t!=i)
print('all block pivots, signs and triangle slack certificates, edge identities, coverage, auxiliary-coordinate separation',flush=True)
# The new identity: use the actual Delta form (including every skip)
# and test the stronger form needed for the one-column shortcut.
base22={J1,J2,*map(E,I),*map(Dt,I),*(L(i,j) for i,j in pairs)}
additional=set(); hits=Counter()
uniform={J1,J2}; HB={H,*map(B,I)}
for i,j in pairs:
    x,l=sorted(set(I)-{i,j})
    r=MT[i][j]
    correction=[(41,sk((r+1,j),y(i,j))),(41,ps((r+1,j),U[j]))]
    terms=correction.copy()
    for c,s in [(56,r),(41,r+1)]:
        mbr,tbr=(s,J0),(s,j)
        assert mbr in big and tbr in off and not edges(tbr)
        additional.add(tbr)
        assert tags(mbr,S)=={y(i,j)} and footprint(mbr)=={n(i,j),a(i,x),a(i,l)}
        intact=sumrows([(2,delta(mbr,n(i,j))),(-1,delta(mbr,a(i,x))),(-1,delta(mbr,a(i,l)))])
        check((1,intact),(-6,ps(mbr,n(i,j))),(3,ps(mbr,a(i,x))),(3,ps(mbr,a(i,l))))
        terms+=[(Q(c,3),intact),(3*c,ps(tbr,n(i,j))),(-c,sk(tbr,y(i,'0')))]
        assert sk(tbr,y(i,'0')) and all(not sk(tbr,y(u,v))for u in set(I)-{i} for v in set(A)-{u})
        for bp in big:
            shared=sp(tbr)&sp(bp)
            if (S,y(i,'0')) in shared:
                hits['MT']+=1
                assert shared<={(S,y(i,'0'))}|{(P,n(i,v))for v in set(I)-{i}}
    assert fixed(sumrows(terms))==-168
    assert not ps((r,j),n(i,j))
    check((56,sk((r,j),y(i,'0'))),(41,sk((r+1,j),y(i,'0'))),(-336,unit))
    # Equivalently, 123 P(T1,n_j) plus the correction and the M
    # value divided by three is exactly 168.
    M0=Mhat[i,j]
    check((123,ps((r+1,j),n(i,j))),*correction,(-168,unit),
          (Q(2,3),M0[n(i,j)]),(-Q(1,3),M0[a(i,x)]),(-Q(1,3),M0[a(i,l)]))
    # Deliberately perturb the S term. The wrong claim must be detected.
    assert sumrows(terms+[(168,unit),(1,sk((r,j),y(i,'0')))])
    assert {u for u in I if any(sk(L(i,j),y(u,v)) for v in set(A)-{u})}=={i,j}
    assert not sk(L(i,j),y(i,j))
for i,j,x,l in tuples:
    tbr=L(i,x)
    assert fixed(sk(tbr,y(i,j)))==2 and not ps(tbr,a(i,l))
    assert fixed(ps(tbr,a(i,x)))==2
    for bp in big:
        shared=sp(tbr)&sp(bp)
        if (S,y(i,j)) in shared:
            hits['L']+=1
            assert shared<={(S,y(i,j)),(P,U[j]),(P,a(i,x)),(P,n(i,j))}
assert len(additional)==24 and len(base22)==22 and len(HB|base22|additional)==51
assert HB|base22|additional<=off and all(not edges(br)for br in base22|additional)
for i in I:
    forbid=HB|uniform|{br for j in set(I)-{i}for br in (E(j),Dt(j))}|{L(x,t)for x,t in pairs if i not in (x,t)}
    for br in forbid:
        assert not sp(E(i))&sp(br)
        assert all(not sk(br,y(i,j))for j in set(A)-{i})
    for j in set(I)-{i}:
        assert not sk(E(i),y(j,'0'))
        assert all(not sk(E(i),y(j,t))for t in set(I)-{j})
for br in additional|base22|HB:
    assert all(not sk(br,word('00',i,i,x)) for i,x in pairs)
print('MT identities 12 x (-168), 12 perturbations rejected, 24 new branches, 51 ordinary, 24 L demands, raw intersections with 854 pure branches:',dict(hits),flush=True)
# Check the older tau argument's finite premises as well. The shorter
# proof does not need it or the classification of one-zero suppliers.
for i,x,k,l in tuples:
    tau=word('0',i,i,x,x)
    assert fixed(sk(L(i,x),tau))==2
    assert {br for br in base22|HB if sk(br,tau)}=={L(i,x),L(x,i)}
    assert not sk(L(i,k),tau)
    assert footprint(L(i,x))-D<={v for t in (i,x) for u in set(I)-{t}for v in [a(t,u),n(t,u)]}
    for bp in big:
        if not sk(bp,tau):continue
        common=sp(bp)&sp(L(i,x))
        assert not common&({(P,n(i,k))}|{(S,word(n(i,k),c)) for c in A})
        assert common&{(S,word(a(i,x),c))for c in A}=={(S,tau)}
    assert not sk(L(i,k),y(i,k)) and not sk(L(k,i),y(i,k))
print('12 weighted MT split identities, lower bound 168/336 on the external fraction in the one-branch case, older tau intersections',flush=True)
# Reproduce the disjoint charges of 19+eta, four and the ordinary six/seven.
def excM(i):return K[i],J0
def excN(i):return K[i],'0'
def excP(i):return K[i]+1,'0'
def excQ(i):return K[i]+1,i
def excR(i,t):return K[i]+1,t
def F(br,c,v):return cell(br,c,v)
def mass(br,c,subset=X):return sumrows((1,F(br,c,v))for v in subset)
m0=Q(224,123);r0=Q(112,69);t0={'000'+j for j in I}
rho={};xvars={}
for i in I:
    mi,ni,pi,qi=excM(i),excN(i),excP(i),excQ(i)
    t=str(int(i)%4+1)
    ri=excR(i,t)
    assert tags(mi,i)<=D and tags(pi,i)<=t0
    assert not diag(mi) and not diag(pi)
    assert fixed(F(mi,t,U[i]))==m0 and fixed(F(pi,t,U[i]))==r0 and fixed(mass(ni,t,t0))==m0
    assert tags(ni,i)==tags(ri,i)=={U[i]} and not tags(qi,i)&D and U[i] not in tags(qi,'0')
    assert all(diag(br)=={i} and U['0'] not in tags(br,'0')for br in [ni,qi,ri])
    assert fixed(F(ri,i,U[i]))==r0 and fixed(F(qi,i,U[i]))==3*r0/4
    rho[i]=sumrows([(1/r0,F(ri,'0',U[i]))])
    for c in A:
        assert tags(mi,c)<={U[i]}|{edge(i,x)for x in I if x not in (i,c)}
        assert tags(pi,c)<={U[i]}|t0
        assert not t0&(tags(ri,c)|tags(qi,c)) and tags(qi,c)&D<=star[i]
    for j in set(I)-{i}:
        v=edge(i,j);rj=excR(i,j)
        assert not tags(mi,i)&tags(excM(j),i) and not tags(mi,i)&tags(excP(j),i)
        assert tags(excM(j),j)&tags(qi,j)<={v}
        assert all(v not in tags(excM(k),j)|tags(excQ(k),j)for k in set(I)-{i,j})
        assert v not in tags(mi,j)
        assert diag(rj)=={i} and not sk(rj,A) and tags(rj,i)=={U[i]}
        assert all(F(rj,c,w)==F(ri,c,w) for c in A for w in X)
        e=word(i,j)
        xv=sumrows([(1/m0,F(mi,i,v))])
        assert xvars.setdefault(e,xv)==xv
        for br in [ri,qi]:check((r0,xv),(-1,F(br,j,v)))
    for b in set(I)-{i}:
        group=[val for (b0,z,mu),val in cost.items() if b0==b and z==word('00',U[i],b)]
        assert group
        for best,prep in group:
            check((6*best-2,unit),*((Q(-m,112),var[k])for k,m in prep.items()),
                  *((-2,xvars[word(i,j)])for j in set(I)-{i}))
check((-3,unit),*((1,v)for v in xvars.values()))
check((-1,unit),*((1,v)for v in rho.values()))
# Recover both simplex parameters directly from nonnegative entries,
# check all 3150 representative ordered inputs including the sixth symbol.
# In particular the second parameter is not the auxiliary rho.
pp={};qq={}
for i in I:
    pp[i]=sumrows([(-Q(1,2),unit)]+[(Q(1,2),xvars[word(i,j)])for j in set(I)-{i}])
    for t in set(I)-{i}:
        qi=sumrows([(Q(69,56),F(excP(i),t,'000'+t))])
        assert qq.setdefault(i,qi)==qi
    t=str(int(i)%4+1)
    check((2*m0,pp[i]),*((-1,F(excM(i),t,v))for v in X if v!=U[i]))
    assert qq[i]!=rho[i]
for vec in [pp,qq]:assert sumrows((1,v)for v in vec.values())==unit
def model_profile(w,t,b):
    z=word(w,t)
    if len(set(z))==5:
        j=next(c for c in A if z.count(c)==2)
        d=(Q(68,3)if b=='0' else 4)if j=='0' else (0 if b!=j else Q(32 if t in ('0',j) else 16,3))
        return sumrows([(d,unit)])
    if len(set(z))==4 and z.count('0')>=2:
        i=next(c for c in I if c not in z)
        coeff=Q(z.count('0'),3)
        return sumrows([(coeff*(8 if b=='0' else Q(7,2) if b==i else 4),unit),
                        (4*coeff,pp[i]),(coeff*(b=='0'),qq[i])])
    return {}
for (w,t),mu in laws.items():
    for b in A:
        best,prep=cost[b,word(w,t,b),mu]
        check((6*best,unit),*((Q(-m,112),var[k])for k,m in prep.items()),(-1,model_profile(w,t,b)))
print('all 3150 ordered representatives match the profile, both simplex parameters recovered as nonnegative entries',flush=True)
def powerset(seq):
    for k in range(len(seq)+1):
        for v in choose(seq,k):yield set(v)
gg=Counter()
for gr in powerset(xvars):
    ne={j:{i for i in I if word(j,i) in gr} for j in I}
    if len(gr)<3 or not all(ne.values()):continue
    for deferred in powerset(I):
        if len(deferred)==4:continue
        count=12+4-len(deferred)+sum(len(s&deferred)+int(bool(s-deferred))for s in ne.values())
        assert count>=19
        if count==19:
            assert len(gr)==3
            gg[tuple(sorted(len(s) for s in ne.values()))]+=1
assert gg=={(1,1,1,3):32,(1,1,2,2):72}
for i,s in zip(I,(119,129,132,141)):
    assert (s,i) in ordinary-off
    for j in I:assert fixed(F((s,i),j,U[j]))==Q(4,9)*(j!=i)
for br,g,s0 in [(J1,Q(56,5),Q(56,5)),(J2,3,12)]:
    assert sp(br)=={(S,A)} and fixed(sk(br,A))==s0
    for c,j in product(A,repeat=2):assert fixed(F(br,c,U[j]))==g*(j!=c)
for i in I:
    assert not sk(Dt(i),A) and not sk(E(i),A)
    assert fixed(sk(B(i),A))==Q(9*112,2*41)
    check((56,F(E(i),i,U['0'])),(-23,F(excQ(i),i,U['0'])),(-28,unit))
    for c in A:
        assert not F(E(i),c,U[i]) and not F(Dt(i),c,U[i])
        assert fixed(mass(E(i),c))==2 and fixed(mass(Dt(i),c))==Q(4,3)
        assert fixed(mass(B(i),c))==Q(224,41)
        for j in A:
            if c==j:continue
            val=F(E(i),c,U[j])
            if c!=i:check((6,val),(9,F(Dt(i),c,U[j])),(-8*(j!=i),unit))
            Vrow=[(1,val),(Q(41,112),F(B(i),c,U[j]))]
            if c=='0':check(*Vrow,(-Q(5,6),unit),(-Q(2,3),rho[j]))
            else:check(*Vrow,(-Q(5,6) if j!='0' else -Q(3,2),unit))
for i,j in pairs:
    offid=[(3,L(i,j)),(3,Dt(i)),(2,E(j)),(-Q(5,14),J1),(-Q(2,3),J2)]
    check(*((m,sk(br,A))for m,br in offid))
    for c,t in product(A,repeat=2):check(*((m,F(br,c,U[t]))for m,br in offid))
print('all exceptional and ordinary premises, 12 profile degree equations, tree counts',dict(gg),flush=True)
# Keep the corrections from the raw equations. They can be removed only
# in the two matching cases, and only with the seventh-stop identities.
def single_gap(i,b,x):
    br=excR(i,b)
    v=old(b,x);bad=word('00',b,b,x)
    assert edges(br)<=star[i]
    hits={w:sum(w[:k]+w[k+1:]==v for k in range(5))for w in tags(br,S)}
    assert {w:z for w,z in hits.items()if z}=={q[i]:1,bad:2}
    assert not any(sk(t,bad)for t in {excM(j) for j in I}|{excN(j) for j in I}|{excP(j) for j in I}|{excQ(j) for j in I})
    assert not any(sk(excR(j,k),bad)for j,k in pairs if k!=b)
    assert not sk(B(x),bad) and not sk((K[i],x),bad)
    return sumrows([(3,ps(br,v)),(-2,sk(br,bad))])
nontrivial=0
for a0,b0,x0,l0 in tuples:
    terms=[]
    for i,b in permutations([a0,b0]):
        for x,l in permutations([x0,l0]):
            terms+=[(123,ps(B(b),old(i,b))),(92,single_gap(i,b,x)),(138,sk(excR(b,i),q[b])),
                    (138,ps(excQ(b),old(x,l))),(138,ps(excQ(b),U[b])),(336,unit)]
    if sumrows(terms):nontrivial+=1
    for i,b in permutations([a0,b0]):
        for x,l in permutations([x0,l0]):
            assert {old(i,x),old(b,x)}<star[l]
            terms+=[(-82,delta((K[l],i),old(i,x))),(328,delta((K[l],i),old(b,x)))]
    for x in [x0,l0]:terms+=[(-246,var[K[x]]),(246*Q(896,41),unit)]
    check(*terms)
assert nontrivial==24
print('corrected R identities 24/24. Without their corrections no test gives a formal identity',flush=True)
# Signs in a possible column dependence. For every chosen B-positive
# column i, coefficient at each other marked endpoint must be opposite.
# Enumerate possible sign patterns without guessing any real values.
for a0 in range(1,5):
    marked=set(I[:a0])
    for positive in powerset(marked):
        if a0==4 and len(positive)<2:continue
        for seq in product((-1,0,1),repeat=a0):
            sg=dict(zip(I,seq))
            if not any(sg[i]for i in positive):continue
            assert any(sg[i] and sg.get(j,0)!=-sg[i]for i in positive for j in I if i!=j)
# This combinatorial bound cannot be raised on support conditions alone:
# one full star, three one-edge columns and only the center B-positive.
example=[{'12':1,'13':1,'14':1}]+[{e:1} for e in ('12','13','14')]
assert rank(example)==3 and rank([example[0]|{'B':1},*example[1:]])==4
print('independent sign census for marked rank, sharp example for the abstract loss with four marks and one positive B',flush=True)
# Count the complete budgets. Directly enumerate m and z through the full
# contradiction budget (183 independent of eta after exceptional charges).
def new_mark(k,f,z):
    return max(7,6+z+min(k+f,3)+int(k+f==4 and f>=2))
def old_mark(k,f,z,b):
    t=2*k-b+f
    return max(7+t//2+(z if b+f else 0),6+z+(t+1)//2)
def budgets(older=False):
    for k in range(5):
        for h in range(7):
            if k and h<2:continue
            for m in range(148,161):
                u=m-(150-k+h)
                if u<0:continue
                for z in range(161-m):
                    if h+z<3:continue
                    for f in range(5-k):
                        if k and h==2 and z<2+int(k==4 if older else f==0):continue
                        if older:
                            for b in range(k+1):
                                if 2*u>=b and m+23+old_mark(k,f,z,b)<=183:yield k,h,z,f,u,b
                        elif m+23+new_mark(k,f,z)<=183:yield k,h,z,f,u
new=set(budgets());older=set(budgets(True))
assert len(new)==45 and len(older)==41 and len([x for x in new if x[0]])==30
assert {x for x in new if not x[0]}=={x[:-1]for x in older if not x[0]}
for k,h,z,f,u,b in older:
    if k==0:assert f+u+h+z<=4 and f<=1
    elif z==0:assert h==3 and u==(b+1)//2 and f<=1
    else:assert h+z==4 and not b+f+u
out=defaultdict(list)
for k,h,z,f,u in sorted(new):
    if not k:
        assert h<=3 and f<=1 and h+z+u+f<=4
        if h==0:label='no G sum'
        if h==1:label='line'
        if h==2:label='two directions'
        if h==3:
            assert u==0 and (not z or not f)
            label='unique lift'
    elif h==2:
        assert (z,k,f,u) in [(2,3,1,0),(3,4,0,0)]
        label='missing active pair' if z==2 else 'R'
    elif z==0:
        if u==0:
            assert f==0 and h<=5 or f==1 and h in (3,4)
            assert h!=4 or f==0 or k==3
            label='triangle or uniqueness'
        elif u==1:
            assert h==3 and (not f or f==1 and k==3) or h==4 and k==4
            label='affine line'
        else:
            assert (h,k,u)==(3,4,2)
            label='three-dimensional stars'
    elif h==3:
        if z==1 and not u and not f:label='A+'
        else:
            assert k>=3 and (k==4 and ((z,u)==(2,0) or (z,u)==(1,1)) or (k,f,z,u)==(3,1,1,0))
            label='three-dimensional stars'
    else:
        assert (h,k,z,u)==(4,4,1,0)
        label='R'
    out['k=0' if not k else 'k>0',label].append((k,h,z,f,u))
print('integer budgets (k,h,z,f,u): new',len(new),'including k>0',sum(k>0 for k,h,z,f,u in new),'conditional BOUND184',len(older))
for key,tup in sorted(out.items()):print(key,sorted(tup))
# Purely finite coloring and A+ checks.
for bad in powerset(I):
    for exempt in powerset(I):
        if len(exempt)>1 or exempt and bad:continue
        arcs={(i,j)for i,j in pairs if i in bad or j not in bad}
        assert any(a0 not in exempt and b0 not in exempt and
            {(d,a0),(d,b0),(d,c0),(a0,b0),(b0,a0)}<=arcs for d,a0,b0,c0 in tuples)
edgeset=set(xvars)
def intra(vs):return {word(i,j)for i,j in choose(vs,2)}
cnt=Counter()
for axes in powerset(edgeset):
    for active in powerset(I):
        if not active or not intra(active)|intra(set(I)-active)<=axes:continue
        if len(axes)+len(active)>4:continue
        assert len(axes)+len(active)==4
        cnt[len(axes),len(active)]+=1
assert cnt=={(3,1):4,(2,2):6}
# Validate both alternatives for z=0 with one slack dimension. A dropped
# exceptional coefficient either leaves a clique of coincident lifts,
# or the complementary graph is bipartite.
for certified in powerset(I):
    if len(certified)<3:continue
    for axes in powerset(edgeset):
        if len(axes)>3:continue
        coincident=any(intra(certified-{v})<=axes for v in certified)
        bipartite=any(intra(X0)|intra(certified-X0)<=axes for X0 in powerset(certified))
        if not (coincident or bipartite):continue
        assert len(axes)>=len(certified)-2
        if len(axes)==2 and len(certified)==4:
            assert set.union(*map(set,axes))==set(I)
print('A+ axes/centers',dict(cnt),'arrow choices and affine line obstruction confirmed')
print('PASS finite checks. Continuous linear arguments are given separately in terminal-exact/terminal.tex.')
