"""Finite premises for the three-changing-edge case. One process, no files written."""
import json, os, platform, runpy, sys
from pathlib import Path
assert __debug__
print(platform.platform(), platform.machine(), sys.version, 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parent/'common'/'rows.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
# Only the machine before the seventh letter, never a concrete terminal table.
first=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    rr=first[Y.index(word(*w[:5]))]; z=Counter()
    for r in (rr['next_skip'],rr['next_read'][w[5]]):
        for s,c in r.items(): z[int(s)]+=672*Q(c)
    assert sum(z.values())==672 and all(a.denominator==1 for a in z.values())
    return z
def rank(rows):
    cols={}; p=1009
    for v in rows:
        rem=dict(v)
        while rem:
            j=max(rem)
            if j not in cols:
                cols[j]={k:a*pow(rem[j],-1,p)%p for k,a in rem.items()}; break
            c=rem[j]
            for k,a in cols[j].items():
                t=(rem.get(k,0)-c*a)%p
                if t: rem[k]=t
                elif k in rem: del rem[k]
    return len(cols)
def star(i):return {V(i,j) for j in notin(i)}
def shared0(z):return foot(z)&shared
def dbl(i,j):return word(0,0,i,i,j)
all_dbl={dbl(i,j)for i,j in permutations(I,2)}
us={(s,c)for s,c in pure if sp[s,c]<={(-2,u)for u in U.values()}}
assert len(us)==20
udirs=[]
for z in us:
    ur={}
    for _,v in sp[z]:
        good=[b for b in (1,4) if not basis.reduce(lin((5,P(z,v)),(-56*b,unit)))]
        assert len(good)==1
        ur[v]=good[0]
    udirs.append(ur)
assert rank(udirs)==5
fm={(K[i]+k,j) for i,j in permutations(I,2) for k in (3,4,5)}
fm.update((s,-1) for i in I for j in U[i]for s,b in Z(i,j))
cs={(K[i]+k,j) for i,j in permutations(I,2) for k in (0,2)}
ord54={J,Jp,*map(D,I),*map(E,I),*(L(i,j)for i,j in permutations(I,2)),*(z for i in I for j in U[i]for z in Z(i,j))}
assert len(fm)==68 and len(cs)==24 and len(ord54)==54
assert not any(shared0(z)for z in fm|ord54|us)
groups=defaultdict(set)
for y,c,b in product(Y,A,A):
    branches={(s,t)for s in mu(y+(c,))for t in (b,-1)if (s,t)in sp}
    if branches<=pure: groups[word(*y,c,b)]|=branches
assert len(groups)==315
X30=set.union(*(edges(i)for i in A))
safe={z for z in groups if not any(sub(i,j)in set(combinations(z,5)) and word(i,i,k,k,t) in set(combinations(z,5)) for i,j,k,t in permutations(I))}
all854=set.union(*(groups[z]for z in safe))|fm|cs|us|{z for z in pure if shared0(z)}
assert len(safe)==275 and len(all854)==854 and all854<=pure
for z in all854: assert any(shared0(z)<=star(i)for i in I)
cand={z for z in safe if len(set(combinations(z,4))&shared)<=1 or set(combinations(z,4))&X30<=shared}
assert len(cand)==251 and len(set.union(*(groups[z]for z in cand)))==726
skipmat={z:Counter(combinations(z,5))for z in cand}
assert rank(skipmat.values())==125
for z in cand:
    s,p=skipmat[z],Counter(combinations(z,4))
    assert all(3*p[v]==sum((1+v.count(c))*s[word(*v,c)] for c in A) for v in X30)
    assert all(foot(b)<=p.keys()for b in groups[z])
    if len(shared&p.keys())>1:
        assert not all_dbl&s.keys()
        assert p.keys()&X30<=shared and any(p.keys()&shared<=star(i) for i in I)
print('PASS 854, 54, 68, 24 and 20 branches, 251 graphs of skip rank >=125, P_U rank >=5 mod 1009')
for r in I:
    cut={z for z in cand if skipmat[z][skip(r)] or len(star(r)&set(combinations(z,4)))>=2}
    assert cut=={word(0,0,0,0,*notin(r))}
    assert rank([skipmat[z]for z in cand-cut])==124
    req={(-2,v)for v in star(r)}
    assert not any(req<=sp[z]for z in ord54|cs|fm|us|set(map(B,I)))
    assert not any(req<=sp[z]or (-1,skip(r))in sp[z]for g in cand-cut for z in groups[g])
    limit=set().union(*sp.values())
    for pp in permutations(notin(r)):
        f=[0,*pp,r]; zz=Counter()
        for w in ('002344','001344','001244','001233','012344','001234'):
            vec=mu(tuple(f[int(c)]for c in w))
            if w=='001234':zz.subtract(vec)
            else:zz.update(vec)
        assert min(zz.values())>=0 and all(zz[K[i]]==0 and zz[K[i]+1]==92 for i in I)
        pool={(s,t)for s in +zz for t in (0,-1)if req<=sp.get((s,t),set())}
        assert h(r) in pool
        limit&=set.union(*(sp[z]for z in pool))
    assert limit==sp[K[r]+1,0]
    assert not any(c==-1 and v in all_dbl|{A} for c,v in limit)
    assert not any(frozenset(v for v in [u] if v in X30-shared)for c,u in limit if c==-2)
    assert all(foot(z)<=shared for z in (h(r),(K[r]+1,0)))
    assert any(sp[z]=={tag for tag in limit if tag[0]<0}for z in groups[next(iter(cut))])
print('PASS all 4 graph deletions give rank >=124 mod 1009, 24 signed rows for three moving V')
alpha,beta,gm=Q(123,112),Q(69,56),Q(41,336)
# k laws are an extra premise, not consequences of the eighth-letter face.
def fixed(i):return lin((1,mass(K[i])),(-Q(896,41),unit))
for i,j,k,t in permutations(I):
    z=(K[i],j); rr=R(i,j); v=V(i,k); y=dbl(j,t)
    for row0 in (z,rr):
        assert shared0(row0)<=star(i)
        assert {w for c,w in sp[row0]if c==-1 and w in all_dbl}=={dbl(j,x)for x in notin(i,j)}
        assert {w for c,w in sp[row0]if c==-1 and v in set(combinations(w,4))}=={skip(i),y}
        assert proj(row0,v)==lin((3,P(row0,v)),(-2,S(row0,y)),(-1,S(row0,skip(i))))
    assert not S(R(i,t),y) and not S(R(i,k),y)
    assert all(not S(row0,y)for row0 in ord54|{H,*map(B,I)})
    assert z in all854 and not P(z,V(i,j))
    assert proj(z,V(i,j))==lin((-1,S(z,skip(i))))
    eq((alpha,P(z,v)),(beta,P(rr,v)),(-beta,P(Qb(i),v)),(-6,unit))
    eq((alpha,S(z,y)),(beta,S(rr,y)),(-9,unit))
    eq((beta,S(rr,skip(i))),(-beta,S(Qb(i),skip(i))),(-alpha,S(B(j),skip(i))))
    eq((alpha,proj(z,v)),(alpha,S(z,skip(i))),(3*beta,P(rr,v)),(-2*beta,S(rr,y)),(-3*beta,P(Qb(i),v)))
    eq((gm,S(z,skip(i))),(gm,S(B(j),skip(i))),(-1,unit))
    for e0 in shared:
        eq(*((gm,proj((K[u],j),e0))for u in I),(1,unit))
    eq(*((gm,P(B(j),word(0,0,u,j)))for u in notin(j)),*((gm,S(B(j),skip(u)))for u in notin(j)),(gm,fixed(j)),(-2,unit))
    assert {(c,w)for c,w in sp[B(j)]if c==-2 and w in shared or c==-1 and set(combinations(w,4))&shared}=={(-2,word(0,0,j,u))for u in notin(j)}|{(-1,skip(u))for u in notin(j)}
    eq(*((beta,P(Qb(i),V(i,u)))for u in notin(i)),(beta,S(Qb(i),skip(i))),(beta,P(Qb(i),U[i])),(-3,unit))
    eq(*((beta,P(h(i),V(i,u)))for u in notin(i)),*((beta,P(Qb(i),V(i,u)))for u in notin(i)),(-beta,mass(K[i]+1)),(12,unit))
    eq((beta,P(h(i),v)),(beta,P(h(k),v)),(beta,P(Qb(i),v)),(beta,P(Qb(k),v)),(alpha,F(M(i),i,v)),(-9,unit))
    eq((beta,P(rr,V(i,j))),(-beta,P(Qb(i),V(i,j))))
    eq((beta,P(Qb(i),U[i])),(-2,unit),(-beta,S(rr,sub(j,i))),(-beta,P(rr,U[i])),
       *((beta*Q(15,46),P((K[i]+2,j),a(j,x)))for x in (k,t)),
       *((-beta*Q(5,46),P((W[i],j),a(j,x)))for x in (k,t)))
    loc=(K[i]+2,j)
    assert loc in all854 and not shared0(loc)
    eq((1,proj(loc,a(j,k))),(-1,proj(loc,n(j,i))),(-3,P(loc,a(j,k))))
print('PASS (B) including recombined identity, G, g+s, conditional row sum, supports, (1), row masses and slack all 24 permutations')
for S0 in combinations(I,3):
    cap=set.intersection(*(sp[B(i)]for i in S0))
    assert sum((c==-2 and w in shared or c==-1 and bool(set(combinations(w,4))&shared)) for c,w in cap)==1
print('PASS any 3 B users preclude a wide label')
for i,j,k,t in permutations(I):
    assert not any(c>=0 and v0 in shared for row0 in (H,B(j),(K[i],j))for c,v0 in sp[row0])
    assert not any(c==-1 and v0 in all_dbl for row0 in ord54|{H,*map(B,I)} for c,v0 in sp[row0])
    assert {v0 for c,v0 in sp[B(i)]&sp[B(j)]if c==-1 and set(combinations(v0,4))&shared}=={skip(k),skip(t)}
    assert {v0 for c,v0 in sp[B(i)]&sp[B(j)]if c==-2 and v0 in shared}=={V(k,t)}
    eq((1,proj(H,V(i,j))),(-3,unit))
    eq((1,P(H,V(i,j))),(-3,unit))
    eq((1,S(H,skip(i))),(-3,unit))
    assert not shared0((K[i]+2,j))
    assert not any(S(z,skip(i))for z in {(K[u],i)for u in I})
    assert not any(S((K[u],j),skip(i))for u in (k,t))
    assert sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,q0)for q0 in star(i)}
print('PASS exact H, shared B-pair intersections, chi, K and H,B exclude the 12 moving residual suppliers')
