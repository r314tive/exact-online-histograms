"""Finite premises for the short 3/130 proof; standard library, no solver."""
import os, platform, runpy, sys, json
from pathlib import Path
assert __debug__
print(platform.platform(), platform.machine(), sys.version, (os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
src=Path(__file__).resolve().parents[1]
basis_ns=runpy.run_path(str(src/'common'/'rows.py'))
globals().update({k:v for k,v in basis_ns.items() if not k.startswith('__')})
alpha,beta,gamma=Q(123,112),Q(69,56),Q(41,336)
N=lambda i:(K[i],0)
Pstar=lambda i:(K[i]+1,0)
T=lambda i:word(0,0,0,i)
Vk=lambda i:{V(i,j) for j in notin(i)}
oneq={(-1,skip(i))for i in I}
allV={(-2,v)for v in shared}
allS={(-1,word(0,0,i,i,j))for i,j in permutations(I,2)}
allT={T(i)for i in I}
diags={(s,i)for s,i in zip((119,129,132,141),I)}
A54={J,Jp,*map(E,I),*map(D,I),*(L(i,j)for i,j in permutations(I,2)),*(z for i in I for p in set(A)-{i}for z in Z(i,p))}
assert len(A54)==54 and all(not (foot(z)&shared) for z in A54)
assert all(not sp[z]&allV for z in diags)
print("PASS 54 ordinary supports, 4 diagonal supports")
def require_pts(z,c):
    return {p for x,p in sp[z] if x==c}
def deficit(i,b):
    v=word(0,0,0,*notin(i))
    terms=[lin((best,unit),(-1,row(prep)))for (w,t),(best,prep,_n)in cost.items()if t==b and word(*w)==v]
    for term in terms[1:]:eq((1,term),(-1,terms[0]))
    return terms[0]
qpar={i:lin((1,deficit(i,0)),(-1,deficit(i,min(notin(i)))),(-4,unit)) for i in I}
for i in I:
    z=N(i)
    for j in notin(i):
        assert not F(z,i,T(j))
        eq((alpha,F(z,j,T(j))),(1,qpar[j]),(1,qpar[i]),(-1,unit))
        for k in notin(i,j):
            eq((alpha,F(z,k,T(j))),(1,qpar[j]),(-1,unit))
    # common.tex (dual) expanded into raw output channels for a single label
    out=Counter()
    for j,k,l in permutations(notin(i)):
        for mul,u,v,c,hist in ((1,j,k,i,[(i,j),(k,l)]),(1,i,j,k,[(j,k),(k,l)]),(2,j,i,k,[(k,k),(j,l)])):
            for a0,b0 in hist:
                y=word(0,0,0,a0,b0)
                for w0,t0 in ((u,mul),(v,-mul)):
                    for cc,vv in sp[z]:
                        if cc==-1 and vv==y or cc in (-2,c) and word(c,*vv)==y:
                            out[w0,cc,vv]+=Q(t0,6)
    nonzero={a:b for a,b in out.items()if b}
    assert nonzero and all(cc>=0 and v in allT for (w,cc,v) in nonzero)
    assert sum(a*int(cc!=i and j[-1]!=w and (cc!=j[-1] or i!=w))for (w,cc,j),a in nonzero.items())==3
    assert alpha*(56-Q(896,41))==Q(75,2)
print('PASS dual: all four indices (all S,P coefficients zero, remaining F gives 3)')
for i in I:
    AS=[(beta,S(Qb(i),skip(i))),(beta,P(Qb(i),U[i]))]
    us=[(beta,P(Qb(i),v)) for v in Vk(i)]
    hs=[(beta,P(h(i),v)) for v in Vk(i)]
    eq(*AS,*us,(-3,unit))
    eq(*hs,*us,(-beta,mass(K[i]+1)),(12,unit))
    assert h(i) in pure and sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,v)for v in Vk(i)}
    assert sp[Pstar(i)]&{(-1,A)}==set()
    assert require_pts(Pstar(i),i)<=allT
    for v in shared:
        eq(*[(1,P((K[j],i),v))for j in I],(-Q(336,41)*int(i in v),unit))
        eq((1,P(H,v)),(-3,unit))
        eq((1,proj(H,v)),(-3,unit))
    assert all(not require_pts(z,c)&shared for z in [B(i),H]for c in A)
    assert {q for q in sp[B(i)] if q[0]<0}=={(-1,A)}|{(-1,skip(j))for j in notin(i)}|{(-2,word(0,0,i,j)) for j in notin(i)}
    assert all(not require_pts((K[j],i),c)&shared for c in A for j in I)
    for j in notin(i):
        z=R(j,i)
        v=V(i,j)
        assert sp[z]&oneq=={(-1,skip(j))}
        assert not any(require_pts(z,c)&allT for c in A)
        assert foot(z)&shared==Vk(j)
        assert not (foot(z)&set().union(*(edges(k)for k in notin(i))))
        assert require_pts(z,j)=={U[j]}
        eq((1,proj(z,v)),(-3,P(z,v)),(1,S(z,skip(j))))
        eq((beta,S(z,skip(j))),(-beta,S(Qb(j),skip(j))),(-alpha,S(B(i),skip(j))))
        eq((1,P(z,v)),(-1,P(Qb(j),v)))
        eq((beta,F(z,j,U[j])),(-2,unit))
        eq((beta,F(z,i,v)),(-alpha,F(N(j),i,v)))
        eq((alpha,F(M(i),i,v)),(beta,P(h(i),v)),(beta,P(h(j),v)),(beta,P(Qb(i),v)),(beta,P(Qb(j),v)),(-9,unit))
        eq((gamma,S((K[j],i),skip(j))),(gamma,S(B(i),skip(j))),(-1,unit))
        assert not foot((K[j]+2,i))&shared
        for vv in shared:
            if vv not in Vk(j): assert vv not in foot((K[j],i))
        eq((1,proj((K[j],i),v)),(1,S((K[j],i),skip(j))))
        eq((1,proj(B(i),v)),(1,S(B(i),skip(j))))
        k,l=sorted(notin(i,j))
        for t in (k,l):
            v2=V(j,t)
            y=word(*v2,i)
            eq((alpha,P((K[j],i),v2)),(beta,P(z,v2)),(-beta,P(Qb(j),v2)),(-6,unit))
            eq((alpha,S((K[j],i),y)),(beta,S(z,y)),(-9,unit))
            for br in (z,(K[j],i)):
                assert {x for x in A if (-1,word(*v2,x)) in sp[br]}=={i,t}
                eq((1,proj(br,v2)),(-3,P(br,v2)),(1,S(br,skip(j))),(2,S(br,y)))
            eq((1,proj((K[j]+2,i),a(i,t))),(-1,proj((K[j]+2,i),n(i,j))),(-3,P((K[j]+2,i),a(i,t))))
        eq((1,P(Qb(j),U[j])),(-1,S(z,sub(i,j))),(-1,P(z,U[j])),(-Q(112,69),unit),
           *((Q(15,46),P((K[j]+2,i),a(i,t))) for t in (k,l)),
           *((-Q(5,46),P((W[j],i),a(i,t))) for t in (k,l)))
print("PASS triangle, R1/R2 and shared K/B/H for all 12 ordered pairs, all 24 transverse identities; LOCAL slack")
layer=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    l=layer[Y.index(word(*w[:5]))]
    return Counter({int(s):Q(c)*672 for s,c in l['next_skip'].items()})+Counter({int(s):Q(c)*672 for s,c in l['next_read'][w[-1]].items()})
special={K[j]+b for j in I for b in (0,1)}
noneK=[mu((*v,c))for v in Y for c in A if not special.intersection(mu((*v,c)))]
assert len(noneK)==561 and set().union(*(x.keys() for x in noneK))==set(range(179))-special
for r,t in permutations(I,2):
    pair={(-2,V(r,j)) for j in notin(r,t)}
    X=(K[r],t)
    Yt=B(t)
    h0={(-1,skip(r))}
    assert {z for i in I for j in I for z in [(K[i],j)]if pair<=sp[z]}=={X,Yt}
    assert all(not pair<=sp[(K[i]+2,j)] for i,j in permutations(I,2))
    assert sp[X]&sp[Pstar(r)]==pair|h0|{(-2,U[r])}
    assert {q for q in sp[Yt]&sp[Pstar(r)] if q[0]<0}==pair|h0
    assert all(not pair<=sp[R(j,i)] for j in notin(r) for i in notin(j))
    assert all(not pair<=sp[z] for z in A54)
    unions=[]
    for perm in permutations(notin(r)):
        change=lambda w:tuple((0,*perm,r)[int(i)] for i in w)
        weights=sum((mu(change(w)) for w in ('002344','001344','001244','001233','012344')),Counter())
        weights.subtract(mu(change('001234')))
        assert min(weights.values())>=0 and all(weights[K[j]]==0 and weights[K[j]+1]==92 for j in I)
        pool={(s,b) for s in +weights for b in (-1,0)if pair<=sp[s,b]}
        unions.append(set().union(*(sp[z] for z in pool)))
    assert set.intersection(*unions)==sp[Pstar(r)]
    assert not allS&sp[Pstar(r)]
    assert foot(Pstar(r))<=Vk(r)
    assert not {p for p in sp[Pstar(r)] if p[0]==-1 and p[1]!=skip(r) and p[1].count(0)!=3}
print('PASS weighted Z intersection and X/Y effect for 12 patterns, 561 histories, all 171 non-special states')
print('supports for j=1,i=2:',support(R(1,2)),support((K[1],2)),support(Pstar(1)),support(B(2)))
# Inputs of the equality case of the twelve residual-supplier count.
for i in I:
    assert require_pts(N(i),i)=={U[i]}
    assert require_pts(M(i),i)==Vk(i) and require_pts(Qb(i),i).isdisjoint(shared)
    ai=lin((Q(1,4),deficit(i,min(notin(i)))),(-1,unit))
    eq(*[(alpha,F(M(i),i,v))for v in Vk(i)],(-2,unit),(-4,ai))
    for j in notin(i):
        v=V(i,j)
        assert require_pts(Qb(i),j)&require_pts(M(j),j)=={v}
        assert {k for k in I if v in require_pts(Qb(k),j)}=={i}
        assert {k for k in I if v in require_pts(N(k),j)}=={i}
        assert {k for k in I if v in require_pts(M(k),j)}=={j}
        assert {k for k in I for t in notin(k)if v in require_pts(R(k,t),j)}=={i}
        eq((alpha,F(M(i),i,v)),(-alpha,F(M(j),j,v)))
        eq((alpha,F(N(i),j,v)),(-beta,F(Qb(i),j,v)))
        eq((beta,F(Qb(i),i,U[i])),(-Q(3,2),unit))
        for t in notin(i):
            assert require_pts(R(i,t),j)<=Vk(i)
            eq((alpha,F(M(i),i,v)),(-beta,F(R(i,t),j,v)))
    for c in A:
        assert all(not require_pts(z,c)&allT for z in (M(i),Qb(i)))
        assert require_pts(Pstar(i),c)<=allT|{U[i]}
for z,w0 in combinations([M(i)for i in I]+[R(i,t) for i in I for t in notin(i)],2):
    if z[0]!=w0[0]:assert any(not require_pts(z,c)&require_pts(w0,c) for c in A)
for z,w0 in combinations([f(i)for i in I for f in (N,Pstar)],2):
    assert any(not require_pts(z,c)&require_pts(w0,c)for c in A)
for z in sp:
    if z in {f(i)for i in I for f in (N,Pstar)}:continue
    for c in A:assert not require_pts(z,c)&allT
for count in range(5):
    for b in combinations(I,count):
        need=sum(len(set(b)-{j})+int(len(set(b)-{j})<3)for j in I)+8-count
        assert need==(12,14,16,17,16)[count]
print('PASS 12-supplier rigidity premises and 16 choices; T exclusion global')
