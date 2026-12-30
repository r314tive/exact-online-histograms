"""Small independent checks for rank.tex, early sections. No project imports, no LP or search.
Run with python3 -IBS front_audit.py from any working directory.
Used inputs besides the table:
[W] Eq. (profile), the fixed P_v(H)=3, h_i pure, and
[C] the preparation sum over K_i at a nonzero seventh letter.
The last two rank counts below use only the stated inequalities of [C]."""
import json
import os
import platform
import sys
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as bags, permutations, product
from pathlib import Path
if not __debug__:
    raise SystemExit('Run with python3 -IBS front_audit.py')
base = Path(__file__).resolve().parents[2]
print(platform.platform(), platform.machine(), sys.version, 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'))
for item in ['unrestricted/shorter-q/rank.tex', 'unrestricted/common/common.tex',
             'unrestricted/common/common.pdf', 'unrestricted/terminal-exact/terminal.tex',
             'unrestricted/terminal-exact/terminal.pdf', 'unrestricted/shorter-q/edits.tex',
             'unrestricted/shorter-q/edits.pdf', 'exact/data/machine179.json']:
    print(item, sha256((base/item).read_bytes()).hexdigest())
A = tuple(range(5))
I = frozenset(A[1:])
K = dict(zip(sorted(I), [44,33,26,20]))
special = {k + b for k in K.values() for b in (0,1)}
def word(*args):
    return tuple(sorted(args))
U = {i: word(*(set(A)-{i})) for i in A}
W = {i: word(0,*U[i]) for i in I}
def V(i,j):
    return word(0,0,*(I-{i,j}))
def G(i):
    return word(0,0,0,0,*(I-{i}))
def parts(z):
    return set(choose(z,4)) | set(choose(z,5))
Y = list(bags(A,5))
data = json.loads((base/'exact/data/machine179.json').read_bytes())['layers'][0]
mu, meet, missing_free = {}, {}, set()
for x, row in zip(Y, data, strict=True):
    for c in A:
        z = (*x,c)
        values = Counter()
        for dist in [row['next_skip'],row['next_read'][c]]:
            for s,t in dist.items():
                m = 672*Q(t)
                assert m.denominator == 1 and m>0
                values[int(s)] += m.numerator
        assert sum(values.values()) == 672
        mu[z] = values
        for s in values:
            meet[s] = Counter(z) if s not in meet else meet[s] & Counter(z)
            if z.count(0) == 1 and len(set(z)) == 4:
                # The past w0 lacks a letter and [W] gives deficit zero.
                # All reads there are prepared and S_01234 is impossible.
                missing_free.add(s)
def mapped(w, pi=A):
    x = tuple(pi[int(b)] for b in w)
    return mu[word(*x[:5]) + (x[-1],)]
noK = [m for m in mu.values() if not (m.keys() & set(K.values()))]
assert len(noK) == 561 and set.union(*(set(m) for m in noK)) == set(range(179))-special
m1 = ['002344','001344','001244','001233']
for r,w in enumerate(m1,1):
    assert {s:t for s,t in mapped(w).items() if s in special} == {K[r]:82,K[r]+1:92}
for r in I:
    assert tuple(sorted(meet[K[r]].elements())) == W[r]
    assert tuple(sorted(meet[K[r]+1].elements())) == W[r]
print('PASS 561 outside histories, 171 reached states, single 82/92 pairs, K and K+1 intersections')
def allowed(s,b):
    return parts(word(*meet[s].elements(), *([b] if b >= 0 else [])))
def signed(pi):
    z = Counter()
    for w in m1 + ['012344']:
        z.update(mapped(w,pi))
    z.subtract(mapped('001234',pi))
    assert min(z.values())>=0
    assert all(z[k] == 0 and z[k+1] == 92 for k in K.values())
    return +z
for r in I:
    hist = (*A,r)
    # The state 75 term H pays the *whole* required read at v avoiding r
    # after 01234r,0. Thus the other reached states cannot prepare v.
    assert mu[hist][75] == 224
    assert mu[hist][132+2*r] == 336
    vcounts = Counter(choose(word(*hist,0),4))
    assert all(vcounts[V(r,j)]*672 == mu[hist][75]*3 for j in I-{r})
    skip134 = set(mu[hist]) - {75}
    for t in I-{r}:
        pair = {V(r,j) for j in I-{r,t}}
        for i in I-{r}:
            for s,b in [(K[i]+1,-1),(K[i],0),(K[i]+1,0),*[(K[i]+1,b) for b in I-{i}]]:
                assert len(pair & allowed(s,b)) <= 1
        # The sum on K_i,b is zero unless b belongs to both V parts.
        # Each K_s,b must also pass the intersection-of-pasts test.
        poss = {(s,b) for s in K.values() for b in I
                if all(b in v for v in pair) and pair <= allowed(s,b)}
        assert poss == {(K[r],t),(K[t],t)}
        target = allowed(K[r]+1,0)
        assert target == ({W[r],U[r]} | {V(r,j) for j in I-{r}}
                          | {word(0,0,0,j) for j in I-{r}}
                          | {word(0,0,0,j,k) for j,k in choose(I-{r},2)})
        pools = []
        for perm in permutations(sorted(I-{r})):
            pi = (0,*perm,r)
            z = signed(pi)
            choices = {(s,b) for s in z if s not in skip134 for b in (-1,0)
                       if pair <= allowed(s,b)}
            # All candidates except h_r,P*_r are pure by a reaching w
            # with a missing letter and zero deficit at b=0.
            assert all(s in missing_free or s==K[r]+1 for s,b in choices)
            assert (K[r]+1,0) in choices
            pools.append(set.union(*(allowed(s,b) for s,b in choices)))
        assert set.intersection(*pools) == target
        assert pools[0] & pools[1] == target
print('PASS 24 signed rows; for 12 (r,t) two permutations suffice after H saturation')
print('PASS pure support has 11 entries, no double skip or S_01234 or local contact')
print('PASS only h,N,P*,R excluded for i!=r. Exact 12 X,Y pairs using K-sum')
# [W] sections 4-5. Independent construction from multisets.
shared = {V(i,j) for i,j in choose(I,2)}
local = {v for v in bags(A,4) if len(set(v))==3} - shared
double = {word(0,0,j,j,x) for j,x in permutations(I,2)}
nparts = {v for v in local if 0 not in v}
bad = [(word(i,*U[j]),word(i,i,k,k,l)) for i,j,k,l in permutations(I)]
allrows = {z:parts(z) for z in bags(A,7) if len(set(z))<5}
keep = {z:p for z,p in allrows.items() if not any(x in p and y in p for x,y in bad)}
graphs = {z:p for z,p in keep.items() if len(shared&p)<=1 or not local&p}
assert (len(allrows),len(keep),len(graphs)) == (315,275,251)
def rank_mod(skiprows, prime=101):
    base = {}
    for z in skiprows:
        x = Counter(choose(z,5))
        while x:
            pivot = min(x)
            val = x[pivot]
            if pivot not in base:
                inv = pow(val,-1,prime)
                base[pivot] = {k:(v*inv)%prime for k,v in x.items()}
                break
            for key, a in base[pivot].items():
                x[key] = (x[key]-val*a)%prime
                if not x[key]:
                    del x[key]
    return len(base)
assert rank_mod(graphs)==125
for z,p in graphs.items():
    assert not (nparts & p and shared & p)
    if len(shared & p)>1:
        assert not (double & p or local & p)
        assert any(shared & p <= {V(i,j) for j in I-{i}} for i in I)
for r in I:
    affected = {z for z,p in graphs.items() if W[r] in p or len(p & {V(r,j) for j in I-{r}})>=2}
    assert affected == {G(r)}
    assert allowed(K[r]+1,0) <= graphs[G(r)]
    assert rank_mod(graphs.keys()-affected) == 124
print('PASS 315->275->251 graphs; skip rank 125; 4 unique graph deletions give 124')
print('PASS ordinary graph exclusions for n plus shared, retained double skips, full P* fit')
# Assuming [C] ordinary-cost inequality and copied-rank lower bounds.
shape20, shapes186 = set(),set()
for spec in bags('defmoru',4):
    d,e,f,m,o,r,u = (spec.count(x) for x in 'defmoru')
    amin = 4+e-f
    kmin = 4*4+2*f+u
    assert amin+kmin>=20
    if amin+kmin==20:
        assert amin==4 and set(spec)<=set('dmor')
        shape20.add(''.join(spec))
    for a in range(amin, 8):
        bmax=186-(160+4*(e+m+r)+5*u+6*(d+f)+7*o+a)
        bmin=max(3+2*m,6-d if not o else 0,4 if d+o==1 else 0)
        if bmax>=bmin:
            shapes186.add((''.join(spec),a,bmax))
assert shapes186 == {('rrrr',4,6),('mrrr',4,6)}
print('PASS local-cost equality types',len(shape20),'compressed 186 before private-rank test',sorted(shapes186))
