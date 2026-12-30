"""Independent audit of prescribed rows and their splits, including price from observables.
No imports from the project. Pure rational arithmetic. Input is three local JSON files.
"""
import json,os,sys,platform,math,hashlib
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations as choose, combinations_with_replacement as cwr, product,permutations
from collections import defaultdict,Counter
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
U=Path(__file__).resolve().parents[1]
def distinct(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
def load(path):
    t=path.read_bytes()
    print(hashlib.sha256(t).hexdigest(),path.name)
    return json.loads(t,object_pairs_hook=distinct)
print(platform.platform(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
z,m,a=load(U/'search186'/'uniform190.json')['layers']
axes=load(U/'search186'/'uniform190-axes.json')
assert z==load(U.parent/'exact'/'data'/'machine179.json')['layers'][0]
I=tuple(range(1,5));A=(0,*I)
Y=list(cwr(A,5)); U0={j:tuple(k for k in A if k!=j)for j in A}
K={1:44,2:33,3:26,4:20}
M=lambda i:(K[i],-1)
N=lambda i:(K[i],0)
P=lambda i:(K[i]+1,0)
B=lambda i:(K[i]+1,i)
R=lambda i,j:(K[i]+1,j)
tag=lambda i:170+5*(i-1)
rest=lambda *ii:tuple(j for j in I if j not in ii)
add=lambda word,c:tuple(sorted((*word,c)))
V=lambda i,j:(0,0,*rest(i,j))
U4=lambda i:(0,0,0,i)
bar=(Q(1,4),)*4
unit=lambda i:tuple(Q(j==i)for j in I)
al=Q(123,112);be=Q(69,56)
def mix(*pairs):
    x=Counter()
    for factor,part in pairs:
        if not factor:continue
        for k,b in part.items():x[k]+=factor*b
    return Counter({j:v for j,v in x.items()if v})
def marginals(row):
    x=Counter()
    for (c,v),b in row.items():
        if c<0:
            for d in A:x[d]+=b
        else:x[c]+=b
    return [x[c]for c in A]
def prep(row):return sum(b for (c,v),b in row.items()if c==-2)
def free(row):return Counter({(c,v):b for (c,v),b in row.items()if c>=0})
def supp(row,c):return {v for d,v in row if c==d}
def raw(row):
    d=Counter()
    for c,rr in enumerate([row['skip'],*row['read']],-1):
        for pos,x in rr.items():
            assert Q(x)>0
            d[c,Y[int(pos)]]=Q(x)
    return d
def histogram(row):
    # Directly forget read decision, including for the prepared part.
    d=Counter()
    for (c,v),b in row.items():
        if c>=0:d[c,add(v,c)]+=b
        elif c==-2:
            for t in A:d[t,add(v,t)]+=b
        elif c==-1:
            for t in A:d[t,v]+=b
        else:raise AssertionError
    return d
def common(x):
    keys=set.intersection(*(supp(x,c)for c in A))
    return {v:min(x[c,v] for c in A)for v in keys}
def recover(obs):
    # Recover S,P,F using only output laws O(c,y) and sums of masses.
    assert min(obs.values())>0 and len(set(marginals(obs)))==1
    sk=common(obs)
    read=Counter()
    for (c,y),b in obs.items():
        if b>sk.get(y,0):
            old=list(y);old.remove(c)
            read[c,tuple(old)]=b-sk.get(y,0)
    pa=common(read)
    out=Counter({(-1,y):v for y,v in sk.items()})
    out.update({(-2,v):t for v,t in pa.items()})
    out.update({(c,v):t-pa.get(v,0)for (c,v),t in read.items()if t>pa.get(v,0)})
    return out
def decode(r):
    assert all(v>0 for v in r.values())and marginals(r)==[1]*5
    rr=Counter({(c,y):x for (c,y),x in r.items()if c>=0})
    for (c,y),x in r.items():
        if c<0:
            for d in A:rr[d,y]+=x
    x=recover(rr)
    assert {y:t for (c,y),t in r.items()if c<0}=={y:t for(c,y),t in x.items()if c==-1}
    return x
def observed(row):
    assert min(row.values())>0
    O=histogram(row)
    assert recover(O)==row
    return O
def tv(x,y):
    bins=Counter()
    for c,v in x.keys()|y.keys():bins[c]+=abs(x[c,v]-y[c,v])
    return max(bins.values(),default=Q())/2
def dist(p,q):return sum(abs(x-y)for x,y in zip(p,q))/2
T={(s,c):{int(l):Q(t)*56 for l,t in d.items()} for s,row in enumerate(m)
   for c,d in enumerate([row['next_skip'],*row['next_read']],-1)if d}
assert len(T)==1046 and set.union(*(set(v) for v in T.values()))==set(range(190))
base=[raw(row)for row in a]
delta=defaultdict(dict)
for t,l,c,pos,*z0 in axes:
    assert t==1 and (c,Y[pos]) not in delta[l]
    delta[l][c,Y[pos]]=tuple(map(Q,z0))
center=list(map(decode,base))
assert set(delta)==set(range(170,190))
@lru_cache(maxsize=256)
def official(p,q):
    ll=center.copy()
    for l,patch in delta.items():
        x=base[l].copy()
        for addr,v in patch.items():x[addr]+=sum(a*b for a,b in zip((*p,*q),v,strict=True))
        ll[l]=decode(Counter({k:t for k,t in x.items()if t}))
    return ll
def branch(rr,L):return mix(*((u,L[l]) for l,u in rr.items()))
C={r:branch(d,center)for r,d in T.items()}
moving={r for r,d in T.items() if any(l in delta for l in d)}
assert moving=={b for i in I for b in (M(i),N(i),P(i),B(i),*(R(i,c)for c in rest(i)))}
assert len(moving)==28 and official(bar,bar)==center
for v in center+list(C.values()):observed(v)
def support_check(C):
    def disjoint(x,y):return any(not supp(C[x],c).intersection(supp(C[y],c))for c in A)
    qbr=[t for i in I for t in [N(i),P(i)]]
    assert all(disjoint(x,y)for x,y in choose(qbr,2))
    blocks=[[M(i)] for i in I]+[[R(i,j)for j in rest(i)]for i in I]
    assert all(disjoint(x,y)for s,t in choose(blocks,2)for x,y in product(s,t))
    U=set(U0.values())
    for i in I:
        star={V(i,j)for j in rest(i)}
        assert supp(C[M(i)],i)<=star
        assert all(supp(C[M(i)],c)<={U0[i]}|star for c in A)
        assert supp(C[B(i)],i)<=U
        assert not {U0[0],U0[i]}&supp(C[B(i)],0)
        assert all(supp(C[B(i)],c)<=U|star for c in A)
        for t in rest(i):
            assert U0[t] not in supp(C[B(i)],t)
            assert supp(C[M(t)],i)&supp(C[B(i)],i)<={U0[t]}
            assert supp(C[M(t)],t)&supp(C[B(i)],t)<={V(i,t)}
            # Crucial exclusivity among ALL FOUR M's and Q's.
            assert all(V(i,t) not in supp(C[M(j)],t) for j in rest(t))
            assert all(V(i,t) not in supp(C[B(j)],t) for j in rest(i))
            assert supp(C[R(i,t)],i)<={U0[i]}
            assert all(supp(C[R(i,t)],c)<=star for c in rest(i))
            assert supp(C[R(i,t)],0)<={U0[i]}|star
    assert all(not C[M(k)][i,U0[i]] for k in I for i in I)
def identities(profile,H):
    p,q=profile
    for i in I:
        mm,bb=H[M(i)],H[B(i)]
        assert marginals(free(mm))==[(2+4*p[i-1])/al]*5
        assert be*bb[i,U0[i]]==Q(3,2)
        for j in rest(i):
            rr=H[R(i,j)]
            assert marginals(free(rr))==[2/be]*5 and be*rr[0,U0[i]]==Q(1,2)
            assert al*mm[j,U0[i]]==2 and al*mm[i,V(i,j)]==2*(p[i-1]+p[j-1])
            for c in rest(i):
                for a0 in rest(i):assert be*rr[c,V(i,a0)]==be*bb[c,V(i,a0)]==2*(p[a0-1]+int(c==a0)*p[i-1])
            assert all(al*H[N(i)][c,U4(j)]==be*H[P(i)][i,U4(j)]==1-q[j-1]for c in rest(i,j))
support_check(C)
corners={}
for i,j in product(I,repeat=2):
    pq=unit(i),unit(j)
    L=official(*pq)
    for l in delta:observed(L[l])
    corners[i,j]={r:branch(T[r],L)for r in moving}
    for b in corners[i,j].values():observed(b)
    identities(pq,corners[i,j])
for r in moving:
    assert mix(*((Q(1,16),v[r])for v in corners.values()))==C[r]
    assert all(v[r].keys()<=C[r].keys()for v in corners.values())
print('PASS observables alone recover SPF for all 190 labels and 1046 branches at center and 16 corners; 28 moving branches')
print('PASS mixed supports, precise M and Q exclusivity, all 12 R variants, masses and q detects')
def rank(rows):
    # Fraction-free sparse elimination, pivot by largest coordinate.
    piv={}
    for source in rows:
        mult=math.lcm(*(Q(s).denominator for s in source.values()))
        row={k:int(mult*u)for k,u in source.items() if u}
        while row:
            a=max(row)
            if a not in piv:piv[a]=row;break
            other=piv[a];x,y=other[a],row[a]
            g=math.gcd(x,y);x//=g;y//=g
            row={k:n for k in row.keys()|other.keys()if (n:=row.get(k,0)*x-other.get(k,0)*y)}
    return len(piv)
def proj(v):return {a:x for a,x in v.items()if a[0]>=0 or a==(-1,A)}
h0={1:3,2:4,3:1,4:2}
s0=lambda i,j:add(U0[j],i)
def functional(i,row):
    r,=rest(i,h0[i],(2,1,4,3)[i-1])
    def sigma(w):
        a,b,c,d=sorted(w)
        return 3*row[-2,(a,b,c,d)]-sum((w.count(j)+1)*row[-1,add(w,j)]for j in A)
    return sigma((i,i,h0[i],r))-sigma((i,i,0,r))
selected=[r for r,d in T.items()if all(l<=156 and l!=49 for l in d)and not any(C[r][-1,s0(i,0)]and C[r][-1,s0(i,h0[i])] for i in I)]
assert len(selected)==923 and rank(C[r]for r in selected)==156
assert all(not proj(C[r]) and all(not functional(i,C[r])for i in I)for r in selected)
diag=[(119,1),(129,2),(132,3),(141,4)]
zz=[(65,2),(88,1),(73,4),(76,3)]
top=[(22,4),(75,-1)]+[(s,t)for i in I for s,t in ((75,i),(132+2*i,-1))]
for i,(s,b) in enumerate(zz,1):
    top.extend([(s,b),(s+1,b)])
    a0=C[s,b]
    assert a0[-1,s0(i,0)]==6
    assert not proj(mix((56,a0),(41,C[s+1,b]),(-Q(224,3),C[75,-1])))
    assert not C[75,-1][-1,s0(i,0)]
    assert all(not C[t,b1][-1,s0(i,0)]and not C[t+1,b1][-1,s0(i,0)]for j,(t,b1)in enumerate(zz,1) if i!=j)
    for key in a0:
        if key in {(-1,A),(-1,s0(i,h0[i]))}:continue
        for j in I:assert functional(j,Counter({key:1}))==-int(i==j and key==(-1,s0(i,0)))
xrows=[C[22,4],C[75,-1]]+[mix((Q(3,4),C[75,i]),(Q(9,8),C[132+2*i,-1]))for i in I]
assert rank(map(proj,xrows))==6
assert rank([{j:C[r][j,U0[j]]for j in I}for r in diag])==4
assert not set(selected+top+diag)&moving
assert all(supp(C[r],c)<=set(U0.values())-{U0[c]}for r in top for c in A)
assert all(supp(C[r],0)=={U0[0]}for r in diag)
assert all(supp(C[r],c)<=set(U0.values())for r in diag for c in A)
for r in top+diag:
    for s in [M(i)for i in I]+[R(i,j)for i,j in permutations(I,2)]:
        assert any(not supp(C[r],c)&supp(C[s],c)for c in A)
print('PASS integer ranks 156,6,4; projections and isolated directions; ordinary/special separation')
def splitting(Llist,J):
    # Only use the minima of the actual A cells. This works for free choices too.
    chunks={}
    for i in J:
        h=tag(i)
        H=Counter({(0,U0[i]):Q(1,2),(i,U0[i]):Q(1,2)})
        for c in rest(i):
            rem=Q(1,2)
            for j in rest(i):
                key=c,V(i,j)
                t=min(rem,*(5*v[h+4][key]for v in Llist))
                if t:H[key]=t
                rem-=t
            assert not rem
        chunks[i]=H
    newT={r:d.copy()for r,d in T.items()}
    for n,i in enumerate(J,190):
        h=tag(i)
        for r,d in newT.items():
            if h+4 in d:
                d[n]=d[h+4]/10
                d[h+4]*=Q(9,10)
            elif h+3 in d:
                assert r==B(i)
                d[h+4]=d[h+3]/10
                d[h+3]*=Q(9,10)
    assert set.union(*(set(d)for d in newT.values()))==set(range(190+len(J)))
    for r,d in newT.items():
        assert min(d.values())>0 and sum(d.values())==sum(T[r].values())
        if r not in moving:assert d==T[r]
    output=[]
    fixed={}
    for v in Llist:
        w=v.copy()
        for i,H in chunks.items():
            h=tag(i)
            w[h+4]=mix((Q(10,9),v[h+4]),(-Q(2,9),H))
            w[h+3]=mix((Q(10,9),v[h+3]),(-Q(10,81),v[h+4]),(Q(2,81),H))
            assert fixed.setdefault(i,w[h+3])==w[h+3]
            w.append(mix((2,H)))
        assert w[:170]==center[:170]
        assert len(w)==190+len(J)
        for b in w[170:]:assert marginals(b)==[1]*5
        for r in moving:assert branch(T[r],v)==branch(newT[r],w)
        output.append([observed(x)for x in w[170:]])
    changed=[j for j,parts in enumerate(zip(*output,strict=True),170) if any(x!=parts[0]for x in parts)]
    return output,changed
def check_tv(out,S,bound):
    maximum=Q()
    for r,t in choose(range(len(S)),2):
        norm=max(dist(S[r][0],S[t][0]),dist(S[r][1],S[t][1]))
        diff=max(tv(x,y)for x,y in zip(out[r],out[t],strict=True))
        assert diff<=norm*bound,(diff,norm,bound)
        if norm:maximum=max(maximum,diff/norm)
    return maximum
def point(*x):return tuple(Q(k,sum(x))for k in x)
def nonconstant(S):return len(set(S))>1
def prescribed(S):
    pp,qq=zip(*S)
    values=[official(*v)for v in S]
    J=[i for i in I if all(min(p[i-1]+p[j-1]for p in pp)+sum(min(p[k-1]for p in pp)for k in rest(i,j))>=Q(1,4)for j in rest(i))]
    hist=Counter()
    for g in range(len(J)+1 if nonconstant(pp)else 1):
        for subset in choose(J,g):
            out,changed=splitting(values,subset)
            want=(12-g if nonconstant(pp)else 0)+8*nonconstant(qq)
            assert len(changed)==want
            check_tv(out,S,Q(1,3)if g else Q(3,10))
            hist[g]+=1
    return len(J),sum(hist.values())
if __name__=='__main__':
    A12=point(1,1,4,4);A13=point(1,4,1,4);A34=point(4,4,1,1)
    Z=[point(*(int(j!=i)for j in I))for i in I]
    eps=10**18
    cases=[[unit(1),unit(1)],[unit(2),unit(3)],[unit(i)for i in I],
           [point(7,7,1,1),point(1,1,7,7)],Z,
           [A12,A13,*Z[1:]],[A12,A34,*Z],[point(0,0,1,1),*Z[2:]],
           [bar,point(eps+4,eps-4,eps,eps)],
           [unit(1),point(1,3,0,0)],[unit(1),point(eps-3,3*eps+3,0,0)]]
    count=Counter()
    for pp in cases:
        for qq in [[bar]*len(pp),[unit(1+t%4)for t in range(len(pp))]]:
            size,n=prescribed(list(zip(pp,qq,strict=True)))
            count[size]+=n
    print('PASS all eligible subsets in',2*len(cases),'prescribed families,',sum(count.values()),'fixed transition tables grouped by g_u',dict(sorted(count.items())))
    print('PASS exact per-branch SPF, nonnegativity, normalized observables, price and TV bounds including 1e-18 offsets')
