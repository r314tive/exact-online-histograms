"""Audit the finite premises independently, using only common/rows.py as input API."""
import os,sys,platform,runpy,json
from pathlib import Path
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
data=runpy.run_path(str(Path(__file__).resolve().parents[1]/'common'/'rows.py'))
globals().update({k:v for k,v in data.items() if not k.startswith('__')})
alpha,beta,xi=Q(123,112),Q(69,56),Q(41,336)
star={j:{V(j,i)for i in notin(j)} for j in I}
families={i:edges(i) for i in I}
all_local=set().union(*families.values())
quads=shared|all_local
def ans(z,c):return {w for k,w in sp[z] if k==c}
def skips_that_hit(z,v):return {w for w in ans(z,-1) if v in set(combinations(w,4))}
def getF(z):return any(k>=0 for k,_ in sp[z])
N=lambda i:(K[i],0)
P0=lambda i:(K[i]+1,0)
T0={word(0,0,0,j)for j in I}
assert alpha==9*xi
# The graph rows from their combinatorial definition, without selection scripts.
all7={z for z in combinations_with_replacement(A,7)if len(set(z))<5}
prep={z:set(combinations(z,4)) for z in all7}
skips={z:Counter(combinations(z,5)) for z in all7}
hist={z for z in all7 if not any(sub(i,j)in skips[z] and word(i,i,k,k,l)in skips[z] for i,j,k,l in permutations(I))}
selected={z for z in hist if len(prep[z]&shared)<=1 or not prep[z]&all_local}
assert (len(all7),len(hist),len(selected))==(315,275,251)
def graph_rank(histograms):
    return face['Basis']().fill([skips[z] for z in sorted(histograms)])
assert graph_rank(selected)==125
for j in I:
    cut={z for z in selected if skip(j)in skips[z] or len(prep[z]&star[j])>=2}
    assert cut=={word(0,0,0,0,*notin(j))} and graph_rank(selected-cut)==124
for z in selected:
    if prep[z]&shared:
        assert all(n(i,j) not in prep[z] and sub(i,j) not in skips[z] for i,j in permutations(I,2))
    if len(prep[z]&shared)>=2:
        assert all(word(0,0,i,i,j) not in skips[z] for i,j in permutations(I,2))
        assert any(prep[z]&shared<=star[j] for j in I)
    for i in I:
        block=prep[z]&families[i]
        if len(block)>=2:
            assert any(block<={word(i,*(set(A)-{p,t})) for t in set(A)-{i,p}} for p in set(A)-{i})
            if not block<={n(i,j) for j in notin(i)}:assert prep[z]&quads<=families[i]
print('PASS graph supports, 315 -> 275 -> 251, integer skip ranks 125 and 124 after any cut',flush=True)
machine=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    key=machine[Y.index(word(*w[:5]))]
    out=Counter()
    for spec in (key['next_skip'],key['next_read'][w[-1]]):
        for state,mass0 in spec.items():
            value=672*Q(mass0)
            assert value>0 and value.denominator==1
            out[int(state)]+=int(value)
    assert sum(out.values())==672
    return out
branches=set()
seen=set()
for past in Y:
    for a0,b in product(A,repeat=2):
        z=word(*past,a0,b)
        if z not in hist:continue
        fam={(s,b0) for s in mu(past+(a0,))for b0 in (-1,b) if (s,b0)in sp}
        if fam<=pure:
            branches.update(fam)
            seen.add(z)
assert len(branches)==790 and seen==hist
Uonly={z for z in pure if sp[z]<={(-2,t) for t in U.values()}}
def fixed_value(z,t):
    v=basis.reduce({-2:1,**P(z,t)})
    assert v.keys()<={-2,-1}
    return Q(v.get(-1,0),v[-2])
assert len(Uonly)==20
assert face['Basis']().fill([{t:fixed_value(z,t)for t in ans(z,-2)}for z in sorted(Uonly)])==5
families_K={(K[j]+b,i)for j,i in permutations(I,2)for b in (0,2,3,4,5)}
families_M={(s,-1)for i in I for p in set(A)-{i} for s,_ in Z(i,p)}
branches.update(Uonly|families_K|families_M)
assert len(branches)==846 and branches<=pure
branches.update(z for z in pure if shared&foot(z))
assert len(branches)==854
for z in branches:
    assert any(foot(z)&shared<=star[j] for j in I)
    for i in I:
        assert any(foot(z)&families[i]<={word(i,*(set(A)-{p,t}))for t in set(A)-{i,p}}for p in set(A)-{i})
ordinary={J,Jp,*map(E,I),*map(D,I)}|{L(i,j)for i,j in permutations(I,2)}|{z for i in I for p in set(A)-{i}for z in Z(i,p)}
assert len(ordinary)==54 and not any(foot(z)&shared for z in ordinary)
print('PASS reconstructed 790 -> 846 -> 854 structural branches, 20 pure U and 54 ordinary',flush=True)
for j in I:
    for t in notin(j):
        required={(-2,V(j,i)) for i in notin(j,t)}
        bounded=set().union(*sp.values())
        for rest in permutations(notin(j)):
            perm=(0,*rest,j)
            def history(x):return mu(tuple(perm[int(d)] for d in x))
            signed=Counter()
            for word0 in ('002344','001344','001244','001233','012344'):signed.update(history(word0))
            signed.subtract(history('001234'))
            assert min(signed.values())>=0 and all(signed[K[k]]==0 and signed[K[k]+1]==92 for k in I)
            candidates={(s,b) for s in +signed for b in (-1,0)if required<=sp[s,b]}
            bounded &= set().union(*(sp[z]for z in candidates))
        assert bounded==sp[P0(j)]
    tags=sp[P0(j)]
    assert (-1,A)not in tags and not (foot(P0(j))&all_local)
    assert all((-1,word(0,0,i,i,x))not in tags for i,x in permutations(I,2))
    assert not any(star[j]<=ans(z,-2) for z in ordinary|families_K|families_M|Uonly|set(map(B,I)))
    assert all(not (star[j]<=ans(R(k,i),-2))for k in notin(j)for i in notin(k))
print('PASS all signed supports and two-mover exclusions including S_u and local blocks',flush=True)
for j in I:
    assert ans(M(j),j)==star[j] and ans(N(j),j)=={U[j]}
    assert all(not (ans(M(j),c)|ans(Qb(j),c))&T0 for c in A)
    eq((beta,F(Qb(j),j,U[j])),(-Q(3,2),unit))
    eq((beta,S(Qb(j),skip(j))),(beta,P(Qb(j),U[j])),*((beta,P(Qb(j),v)) for v in star[j]),(-3,unit))
    for i in notin(j):
        v=V(j,i)
        assert {k for k in I if v in ans(M(k),i)}=={i}
        assert {k for k in I if v in ans(Qb(k),i)}=={j}
        assert {k for k in I if v in ans(N(k),i)}=={j}
        assert {k for k in I for t in notin(k)if v in ans(R(k,t),i)}=={j}
        assert ans(M(i),i)&ans(Qb(j),i)=={v}
        eq((beta,P(h(j),v)),(beta,P(h(i),v)),(beta,P(Qb(i),v)),(beta,P(Qb(j),v)),(alpha,F(M(j),j,v)),(-9,unit))
        eq((alpha,F(N(j),i,v)),(-alpha,F(M(j),j,v)))
        eq((beta,F(Qb(j),i,v)),(-alpha,F(M(j),j,v)))
        for t in notin(j):
            carrier=R(j,t)
            assert ans(carrier,j)=={U[j]} and ans(carrier,i)<=star[j]
            assert all(not ans(carrier,c)&T0 for c in A)
            eq((beta,F(carrier,j,U[j])),(-2,unit))
            eq((beta,F(carrier,i,v)),(-alpha,F(M(j),j,v)))
        carrier=R(j,i)
        assert (-1,A) not in sp[carrier]
        assert foot(carrier)&shared==star[j] and foot(carrier)-shared<=families[i]
        assert skips_that_hit(carrier,v)=={skip(j)}
        eq((beta,P(carrier,v)),(-beta,P(Qb(j),v)))
        eq((beta,S(carrier,skip(j))),(-beta,S(Qb(j),skip(j))),(-9*xi,S(B(i),skip(j))))
for z1,z2 in combinations([M(i)for i in I]+[R(j,i)for j,i in permutations(I,2)],2):
    if z1[0]!=z2[0]:assert any(not ans(z1,c)&ans(z2,c) for c in A)
print('PASS F exclusions, 12 orders of R identities including label-wise negative terms',flush=True)
# The seventh stop gives four more individual laws. They are essential
# for sum(s+p)=2 and cannot be inferred merely from the bare mean face.
menus={}
for past in Y:
    for last6 in A:
        past6=past+(last6,)
        permitted=set.intersection(*(set(combinations(word(*past6,b),5)) for b in A))
        for state in mu(past6):
            menus[state]=menus.get(state,permitted)&permitted
target=(*A,0)
for i in I:
    q0=skip(i)
    assert menus[K[i]]=={q0}
    assert [s for s in mu(target) if q0 in menus[s]]==[K[i]]
    assert min(Counter(combinations(word(*target,b),5))[q0]for b in A)==1
    assert Q(56*672,21*mu(target)[K[i]])==Q(896,41)
new_rank=basis.fill([lin((1,mass(K[i])),(-Q(896,41),unit)) for i in I],ignore=(-1,))
print('PASS seventh-stop support and all k(K)=896/41; augmented rank',new_rank,flush=True)
for i in I:
    assert ans(B(i),-1)<={A}|{skip(j)for j in notin(i)}
    assert ans(B(i),-2)<={word(0,0,i,j)for j in notin(i)}
    assert not foot(B(i))&all_local
    for j in notin(i):
        ab=(K[j],i)
        v=V(i,j)
        assert foot(ab)<=families[i]|star[j]
        assert skips_that_hit(ab,v)==skips_that_hit(B(i),v)=={skip(j)}
        assert v not in ans(ab,-2)|ans(B(i),-2)
        assert ans(ab,-1)<={sub(i,j),skip(j)}|{word(0,0,i,i,x)for x in notin(i,j)}
        eq((xi,S(ab,skip(j))),(xi,S(B(i),skip(j))),(-1,unit))
        for t in notin(i,j):assert not S((K[t],i),skip(j))
    for v in shared:
        eq(*((xi,proj((K[t],i),v)) for t in I),(1,unit))
    eq(*((xi,S(B(i),skip(j))) for j in notin(i)),*((xi,P(B(i),word(0,0,i,j)))for j in notin(i)),(-2,unit))
for v in shared:
    eq((1,P(H,v)),(-3,unit))
    eq((1,proj(H,v)),(-3,unit))
for j,i in permutations(I,2):
    eq((beta,P(Qb(j),U[j])),(-2,unit),(-beta,S(R(j,i),sub(i,j))),(-beta,P(R(j,i),U[j])),
       *((-beta*Q(5,46),P((W[j],i),a(i,x))) for x in notin(j,i)),
       *((beta*Q(15,46),P((K[j]+2,i),a(i,x))) for x in notin(j,i)))
print('PASS lifts G and L, all pivot, star, retained-skip and sign conditions, slack and H',flush=True)
for i,j in permutations(I,2):
    carrier=R(j,i)
    m=n(i,j)
    sigma=sub(i,j)
    for b in (0,2,3,4,5):
        row0=(K[j]+b,i)
        assert row0 in branches and not any(P(row0,n(i,t))for t in notin(i))
        for t in notin(i):
            assert skips_that_hit(row0,n(i,t))<=({sigma} if t==j else set())
        if b:assert not foot(row0)&shared and foot(row0)<=families[i]
    assert all(sigma not in ans((K[t],x),-1) for t,x in permutations(I,2) if (t,x)!=(j,i))
    assert all(m not in ans(z,-2)for z in families_K|set(map(B,I))|set(map(P0,I)))
    assert all(n(i,x)not in ans(carrier,-2) and not skips_that_hit(carrier,n(i,x))for x in notin(i,j))
    assert all(m not in ans(R(t,i),-2)|ans(R(j,t),-2) for t in notin(i,j))
    assert skips_that_hit(carrier,m)=={sigma}
    local_basis=face['Basis']()
    local_basis.by=basis.by.copy()
    local_basis.pos=basis.pos.copy()
    local_basis.fill([S((K[j]+b,i),sigma)for b in (2,3,4,5)],ignore=(-1,))
    for scalar,row0 in [(xi,S((K[j],i),sigma)),(beta/9,proj(carrier,m)),(beta/9,S(carrier,sigma))]:
        assert not local_basis.reduce(lin((scalar,row0),(-1,unit)))
print('PASS 12 independent type-o conditional identities, 3+3 distinct carrier roles per block')
def sufficient(indices):
    test=face['Basis']()
    test.by=basis.by.copy()
    test.pos=basis.pos.copy()
    test.fill([S((K[j]+b,i),sub(i,j))for b in indices],ignore=(-1,))
    return all(not test.reduce(lin((scalar,row0),(-1,unit))) for scalar,row0 in [
        (xi,S((K[j],i),sub(i,j))),(beta/9,proj(R(j,i),n(i,j))),(beta/9,S(R(j,i),sub(i,j)))])
ok0=set()
for k0 in range(5):
    for sub0 in combinations((2,3,4,5),k0):
        found=True
        for i,j in permutations(I,2):
            if not sufficient(sub0):
                found=False
                break
        if found and not any(set(t)<=set(sub0)for t in ok0):ok0.add(sub0)
print('Minimal subsets sufficient uniformly for all three conditional formulas:',sorted(ok0))
