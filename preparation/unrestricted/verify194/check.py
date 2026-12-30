"""Exact, self-contained finite checks for the 194 and 197 terminal tables."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[2]
C, I = tuple(range(5)), (1, 2, 3, 4)
K = dict(zip(I, (45, 34, 27, 21)))
PRE, SKIP = -2, -1
BR = (SKIP,) + C
FIVE = tuple(combinations_with_replacement(C, 5))
U = tuple(tuple(x for x in C if x != i) for i in C)
E = {(0, 0, a, b) for a, b in combinations(I, 2)}
T = {(0, 0, 0, i) for i in I}
# Integer probability units per layer. Exact divisibility is checked on input.
L6, L7, L8 = 672, 13174539840, 79200
W = L7 * L8
Z = (0,) * 8

def distinct(items):
    d = dict(items)
    assert len(d) == len(items)
    return d

def load(name):
    data = (ROOT / (name + '.json')).read_bytes()
    print(sha256(data).hexdigest(), name + '.json')
    return json.loads(data, object_pairs_hook=distinct)

def number(s, unit):
    assert isinstance(s, str)
    q = Q(s) * unit
    assert q.denominator == 1
    return q.numerator

def hist(h, a):
    return tuple(sorted(h + (a,)))

def old(y, c):
    z = list(y)
    z.remove(c)
    return tuple(z)

def mixture(weights, vectors):
    out = {}
    for i, t in weights.items():
        for key, x in vectors[i].items():
            out[key] = out.get(key, 0) + t * x
    return out

def plus(a, b):
    return mixture({0:1, 1:1}, (a, b))

def split(r):
    # Raw stop response -> skip + prepared + nonnegative residual.
    law = dict(r)
    for c, v in r:
        if c != 0:
            continue
        x = min(r.get((i, v), 0) for i in C)
        if x:
            law[PRE, v] = x
            for i in C:
                law[i, v] -= x
                if not law[i, v]:
                    del law[i, v]
    return law

def raw(law):
    out = {}
    for (c, t), x in law.items():
        for i in C if c == PRE else (c,):
            out[i, t] = out.get((i, t), 0) + x
    return out

def prep(law):
    return sum(x for (c, t), x in law.items() if c == PRE)

def family(name, m, d):
    f = load(name)
    assert f['k'] == 5 and list(map(len, f['layers'])) == [126, 179, m]
    a, b, t = f['layers']
    assert a == d[0]
    assert all(r[k] == s[k] for r, s in zip(b, d[1]) for k in ('read', 'skip'))
    ax = {}
    for kind, i, c, j, *delta in load(name + '-axes'):
        assert len(delta) == 8 and (kind, i, c, j) not in ax
        if kind == 0:
            assert i in K.values() and c == SKIP and 126 <= j <= 131
            assert str(j) in b[i]['next_skip']
        else:
            assert kind == 1 and m-20 <= i < m and c in C and str(j) in t[i]['read'][c]
        vec = tuple(number(x, (L7, L8)[kind]) for x in delta)
        assert any(vec) and sum(vec[:4]) == sum(vec[4:]) == 0
        ax[kind, i, c, j] = vec
    assert len(ax) == 396
    assert {i for k,i,c,j in ax if k == 1} == set(range(m-20, m))
    assert {i for k,i,c,j in ax if k == 0} == set(K.values())
    # No path multiplies a varying transition by a varying response.
    assert not {j for k,i,c,j in ax if k == 0} & {i for k,i,c,j in ax if k == 1}
    return f['layers'], ax

def read_layer(rows, unit, dest, axes=None, p=0, q=0):
    stops, tr = {}, {}
    for i, r in enumerate(rows):
        assert len(r['read']) == 5
        assert set(r) == ({'read','skip','next_read','next_skip'} if dest else {'read','skip'})
        if dest:
            assert len(r['next_read']) == 5
        def cells(vec, c, trans):
            out = {}
            bound = dest if trans else 126
            for j0, v in vec.items():
                j = int(j0)
                assert str(j) == j0 and 0 <= j < bound
                x = number(v, unit)
                if axes and p and (unit == L8 or (unit == L7 and trans)):
                    d = axes.get((int(not trans), i, c, j), Z)
                    x += d[p-1] + d[3+q]
                assert x >= 0
                if x:
                    key = j if trans else (c, FIVE[j] if c == SKIP else old(FIVE[j], c))
                    out[key] = x
            return out
        stop = {}
        for c in BR:
            z = cells(r['skip'] if c == SKIP else r['read'][c], c, False)
            if c == SKIP:
                skip = sum(z.values())
            else:
                assert sum(z.values()) + skip == unit
            stop.update(z)
            if dest:
                v = cells(r['next_skip'] if c == SKIP else r['next_read'][c], c, True)
                assert sum(v.values()) == sum(z.values())
                if v:
                    tr[i,c] = v
        stops[i] = split(stop)
    return stops, tr

@lru_cache(None)
def wanted(w):
    # Rebuild the forced joint law from positions, independently of formula (laws).
    ys = [Counter(tuple(sorted(y)) for y in combinations(w+(c,), 5)) for c in C]
    common = ys[0].copy()
    for cnt in ys[1:]:
        common &= cnt
    out = {(SKIP, y):x for y,x in common.items()}
    for c,cnt in enumerate(ys):
        for y,x in (cnt-common).items():
            out[c,old(y,c)] = x
    return out, prep(split(out)), comb(len(w)+1, 5)

def check_stop(law, w, unit):
    correct, oracle, denominator = wanted(w)
    result = raw(law)
    assert result.keys() == correct.keys()
    assert all(result[k]*denominator == x*unit for k,x in correct.items())
    # 4032 clears every deficit at the center and at all 16 vertices.
    loss, rem = divmod(4032*(oracle*unit - prep(law)*denominator), denominator*unit)
    assert rem == 0 and loss >= 0
    return loss

def prefixes(d):
    assert list(map(len,d)) == [126,179,176]
    first, tr = read_layer(d[0], L6, 179)
    choices, reached = [], set()
    for j,h in enumerate(FIVE):
        assert check_stop(first[j], h, L6) == 0
        mult = factorial(5)//prod(factorial(h.count(i)) for i in C)
        for a in C:
            mu = plus(tr.get((j,SKIP),{}), tr.get((j,a),{}))
            assert sum(mu.values()) == L6
            reached.update(mu)
            choices.append((h, a, mu, mult))
    assert reached == set(range(179)) and sum(r[3] for r in choices) == 5**6
    return choices

def loss_formula(h, a, b, p, q):
    # Degrees p,q are vertex numbers. 0,0 denotes the barycenter.
    w = h+(a,)
    if len(set(w)) == 5:
        j = next(i for i in C if w.count(i) == 2)
        if not j:
            return 272 if b == 0 else 48
        if b != j:
            return 0
        return 128 if a in (0,j) else 64
    m = w.count(0)
    if len(set(w)) == 4 and m >= 2:
        i, = set(C)-set(w)
        x, y = (4*int(i==p),4*int(i==q)) if p else (1,1)
        return m*((32+4*x+y) if b == 0 else ((14 if b == i else 16)+4*x))
    return 0

def check_words(choices, mid, branches, p, q):
    total = peak = n = 0
    for h, a, mu, mult in choices:
        w = hist(h, a)
        if not p:
            assert check_stop(mixture(mu,mid), w, L6*L7) == 0
        for b in C:
            weights = {(s,c):x for s,x in mu.items() for c in (SKIP,b) if (s,c) in branches}
            loss = check_stop(mixture(weights,branches), hist(w,b), L6*W)
            assert loss == loss_formula(h,a,b,p,q), (h,a,b,p,q,loss)
            total += mult*loss
            peak = max(peak,loss)
            n += mult
    assert n == 5**7 and Q(total,n*4032) == Q(48,15625) and Q(peak,4032) == Q(17,252)
    return total, peak

def evaluate(model, p, q, center):
    (a,b,t), axes = model
    mid, tr = read_layer(b, L7, len(t), axes, p, q)
    lab, _ = read_layer(t, L8, 0, axes, p, q)
    assert {j for row in tr.values() for j in row} == set(lab)
    br = {k:mixture(v, lab) for k,v in tr.items()}
    assert len(br) == 1049
    # In a varying skip row each varying weight goes to its own fixed pure response.
    assert {next(iter(lab[j])) for j in range(126,132)} == {(PRE,v) for v in E}
    assert all(len(lab[j]) == 1 for j in range(126,132))
    for k in K.values():
        for j,x in tr[k,SKIP].items():
            if 126 <= j <= 131:
                assert br[k,SKIP][next(iter(lab[j]))] == x*L8
    for row in br.values():
        assert split(raw(row)) == row
    if center:
        for here,base in ((lab,center[0]),(br,center[1])):
            assert here.keys() == base.keys()
            # A minimizing letter at the center is minimizing at every vertex.
            assert all(row.keys() <= base[k].keys() for k,row in here.items())
    return lab, br, mid

def rank(rows):
    # Sparse ordinary rank over Q; no floating or modular tests.
    piv = {}
    for row in rows:
        a = dict(row)
        while a:
            j = min(a)
            if j not in piv:
                piv[j] = {k:Q(x, a[j]) for k,x in a.items()}
                break
            c = a[j]
            for k,x in piv[j].items():
                a[k] = a.get(k, 0) - c*x
                if not a[k]:
                    del a[k]
    return len(piv)

def projection(r):
    return {(c,U.index(v)):Q(x,W) for (c,v),x in r.items() if c in C and v in U}

def diagonal(r):
    return {i for i in C if (i,U[i]) in r}

def support(r,c):
    return {v for (k,v) in r if k==c}

def extra(br):
    special = set()
    for i,k in K.items():
        keys = [(k-1,SKIP), (k,0), (k,next(j for j in I if j!=i)), (k-1,0), (k,i)]
        special.update([(k-1,SKIP),(k-1,0)] + [(k,j) for j in C])
        m, p, r, n, z = (br[key] for key in keys)
        for t,den,allow in ((m,41,E),(p,46,T),(r,138,{U[i]})):
            assert t[0,U[i]]*den == W and support(t,0) & set(U) == {U[i]}
            assert support(t,i) <= allow
        assert support(n,i) <= {U[i]} and sum(n.get((0,v),0) for v in T)*41 == W
        assert z[i,U[i]]*46 == W
        assert all(U[0] not in support(x,0) for x in (m,p,r,n,z))
        assert not support(r,0) & T and not support(z,0) & (T|{U[i]})
        assert not diagonal(m) and not diagonal(p)
        assert all(diagonal(x)=={i} for x in (r,n,z))
    assert len(special) == 28
    return special

def pure_skip(br,p,q):
    for i,k in K.items():
        row = br[k,SKIP]
        assert row[SKIP,hist(U[i],0)]*23 == 3*W and row[PRE,U[i]]*23 == W
        assert len(row) == 5
        for j in I:
            if j != i:
                v = (0,0)+tuple(sorted(set(I)-{i,j}))
                xi = int(p==i)-Q(1,4) if p else Q(0)
                xj = int(p==j)-Q(1,4) if p else Q(0)
                assert Q(row[PRE,v],W) == Q(4,69)-(xi+3*xj)/138

def classify(br):
    special = extra(br)
    pure, diag, off, pos = {}, {}, {}, {}
    for k,r in br.items():
        if k in special:
            continue
        assert all(v in U for c,v in r if c in C)
        if (SKIP,C) in r:
            pos[k] = r
        elif diagonal(r):
            assert support(r,0) <= {U[0]}
            diag[k] = {i:r[i,U[i]] for i in diagonal(r)}
        elif projection(r):
            off[k] = projection(r)
        else:
            pure[k] = r
    sizes = tuple(map(len,(pure,diag,off,pos)))
    assert sizes == (926,8,25,62) and rank(diag.values()) == 4
    bs = {(k,SKIP) for k in K.values()}
    const = {k:r for k,r in pure.items() if k not in bs}
    assert len(const)==922 and rank(const.values())==160
    hs = [pure[k].keys() for k in sorted(bs)]
    assert all(len(a & b)==1 for a,b in combinations(hs,2))
    skip_keys = {(SKIP,hist(U[i],0)) for i in I}
    separated = [r for r in const.values() if all(len(r.keys() & h)<=1 for h in hs)]
    assert len(separated)==830 and rank(separated)==156
    assert all(not (r.keys() & skip_keys) for r in separated)
    for i,s in enumerate((153,113,110,108),1):
        assert const[s,0].keys()=={(SKIP,hist(U[i],0)),(PRE,U[i])}
    print('ordinary pure, diagonal, off-diagonal, positive S:', sizes,
          'ranks pure constant/separated=160/156, diagonal=4, off-diagonal=', rank(off.values()))
    return off, special | bs

def g_form(a,b):
    # Coordinates are (a_1,...,a_4; b_1,...,b_4) in the eight-dimensional span.
    A,B = sum(a), sum(b)
    g = {}
    for i in I:
        g[i,0] = (A+3*a[i-1])/4
        g[0,i] = a[i-1] + (B-b[i-1])/3
        for j in I:
            if i != j:
                g[i,j] = 3*a[j-1]/4 + (B-b[j-1])/2 - b[i-1]/6
    assert all(isinstance(x,Q) and x >= 0 for x in g.values())
    return {k:x for k,x in g.items() if x}

def nine(g):
    e = [g[75,i] for i in I]
    d = [g[132+2*i,SKIP] for i in I]
    h, x = g[75,0], g[134,0]
    assert rank(e+d) == rank(g.values()) == 8
    for i in I:
        assert e[i-1] == g_form([Q(j!=i,84) for j in I], [Q(0)]*4)
        assert d[i-1] == g_form([Q(j!=i,378) for j in I], [Q(j==i,63) for j in I])
    assert h == g_form([Q(0)]*4, [Q(1,112)]*4)
    a = [Q(1,147)]+[Q(11,2646)]*3
    b = [-Q(13,7056)]+[-Q(1,1176)]*3
    assert x == g_form(a,b) and max(b)<0 and 3*a[0]>sum(a)
    print('194 obstruction X=(134,0), b strictly negative, 3a1-sum(a)=',3*a[0]-sum(a))

def twelve(g):
    h = g[75,0]
    e = [g[75,i] for i in I]
    d = [g[132+2*i,SKIP] for i in I]
    rows = [h]+e+d+[g[119,2],g[129,1],g[132,1]]
    assert rank(rows) == rank(g.values()) == 11
    for x in product(C,repeat=2):
        assert 40*h.get(x,0)+4*sum(r.get(x,0) for r in e)==21*sum(r.get(x,0) for r in d)
    for i in I:
        assert not any(j == i for c,j in d[i-1]) and (i,0) not in d[i-1]
    assert e[0][1,0] > 0 and not any(j==1 for c,j in e[0])
    for r in rows:
        f = lambda i,j: r.get((i,j),0)
        for j in (2,3,4):
            t = min(set(I)-{1,j})
            assert f(1,0)-f(j,0) == 3*(f(j,1)-f(1,j))-2*(f(t,1)-f(t,j))
    print('197 obstruction: 12 rows, rank 11, relation and all three span identities checked')

def difference(a,b):
    keys = a.keys() | b.keys()
    return {k:a.get(k,0)-b.get(k,0) for k in keys if a.get(k,0)!=b.get(k,0)}

def main():
    d = load('exact/data/machine179')
    assert d['k']==5
    choices = prefixes(d['layers'])
    one = family('unrestricted/flex-review/affine194',194,d['layers'])
    two = family('constrained/affine197',197,d['layers'])
    del d
    bases = [None,None]
    for p,q in [(0,0)]+list(product(I,repeat=2)):
        current = [evaluate(m,p,q,base) for m,base in zip((one,two),bases)]
        a,b = [x[1] for x in current]
        assert a.keys()==b.keys()
        if not p:
            bases = current
            new, allowed = classify(a)
            orig, allowed2 = classify(b)
            assert allowed == allowed2
            nine(new)
            twelve(orig)
            change = {k:difference(a[k],b[k]) for k in a if a[k]!=b[k]}
            assert len(change) == 80 and all(raw(a[k]) != raw(b[k]) for k in change)
            assert [Q(raw(x[134,SKIP]).get((1,U[0]),0),W) for x in (a,b)] == [Q(1,504),Q(0)]

            print('Different branch laws:',len(change),sorted(change))
            print('R_1(U_0) at (134,skip) for 194 vs 197:',
                  [Q(raw(x[134,SKIP]).get((1,U[0]),0),W) for x in (a,b)])
        else:
            assert {k:difference(a[k],b[k]) for k in a if a[k]!=b[k]} == change
            for (_,br,_),(_,base,_) in zip(current,bases):
                assert all(k in allowed or br[k] == base[k] for k in br)
                extra(br)
        for x in (a,b):
            pure_skip(x,p,q)
        totals = [check_words(choices,mid,br,p,q) for _,br,mid in current]
        assert totals[0]==totals[1]
        print('PASS p,q',p,q,'loss units 1/4032 (sum over 5^7, max)',totals[0])
    print('PASS all 17 tables per family, 5^8 inputs each, mean 48/15625, peak 17/252')

if __name__ == '__main__':
    main()

