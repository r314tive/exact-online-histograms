"""Independent exact check of the common 217-label continuation family.

Run from any directory: nice -n 15 /usr/bin/python3 -IBS path/to/mix-audit.py
Inputs are JSON only. No imports from the project, no LP solver, no writes.
This is a finite construction check, not a proof of the LP lower bound.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled")
ROOT = Path(__file__).resolve().parents[1]
A = tuple(range(5))
I = A[1:]
Y = tuple(combinations_with_replacement(A, 5))
X = tuple(combinations_with_replacement(A, 4))
YID = {y: j for j, y in enumerate(Y)}
EXT = {v: tuple((c, YID[tuple(sorted(v + (c,)))]) for c in A) for v in X}


def unique(pairs):
    ans = dict(pairs)
    assert len(ans) == len(pairs)
    return ans


def load(rel):
    raw = (ROOT / rel).read_bytes()
    print(sha256(raw).hexdigest(), rel, flush=True)
    return json.loads(raw, object_pairs_hook=unique)


def decode(row, pref="", size=126):
    assert len(row[pref + "read"]) == 5
    flat = {}
    for c, part in enumerate([row[pref + "skip"]] + row[pref + "read"], -1):
        for key, x in part.items():
            t = int(key)
            assert str(t) == key and 0 <= t < size and Q(x) > 0
            flat[c, t] = Q(x)
    return flat


def prepared(r):
    return {v: z for v, cols in EXT.items()
            if cols[0] in r and (z := min(r.get(k, 0) for k in cols)) > 0}


def verify_row(r):
    mass = Counter()
    for (c, t), x in r.items():
        assert x > 0 and -1 <= c < 5 and 0 <= t < 126
        assert c == -1 or c in Y[t]
        mass[c] += x
    assert all(mass[-1] + mass[c] == 1 for c in A)
    return prepared(r)


def split(row, size):
    r = decode(row)
    verify_row(r)
    tr = decode(row, "next_", size)
    out = {}
    for c in (-1,) + A:
        out[c] = {t: x for (j, t), x in tr.items() if j == c}
        assert sum(out[c].values()) == sum(x for (j, _), x in r.items() if j == c)
    return r, out


@lru_cache(None)
def target(past):
    # Enumerate sets of positions, independently of the formulas in the LP.
    raw = [Counter(YID[part] for part in combinations(tuple(sorted(past + (c,))), 5))
           for c in A]
    denom = sum(raw[0].values())
    shared = raw[0].copy()
    for counts in raw[1:]:
        shared &= counts
    r = {(-1, t): Q(n, denom) for t, n in shared.items()}
    for c, counts in enumerate(raw):
        r.update({(c, t): Q(n, denom) for t, n in (counts - shared).items()})
    return r, sum(verify_row(r).values())


def pack(mu):
    assert sum(mu.values()) == 1 and min(mu.values()) > 0
    d = lcm(*(x.denominator for x in mu.values()))
    return d, tuple((i, int(d*x)) for i, x in mu.items())


def advance(mu, trans, c):
    ret = Counter()
    for i, x in mu.items():
        for b in (-1, c):
            for j, w in trans[i][b].items():
                ret[j] += x*w
    return dict(ret)


def expected_price(w, b, point):
    if len(set(w)) == 5:
        j = next(x for x in A if w.count(x) == 2)
        if j == 0:
            return Q(68, 3) if b == 0 else 4
        if b != j:
            return 0
        return Q(32 if w[-1] in (0, j) else 16, 3)
    if len(set(w)) == 4 and w.count(0) >= 2:
        i = next(x for x in I if x not in w)
        p, q = (Q(1,4),)*2 if point is None else tuple(int(k == i) for k in point)
        base = 8+q if b == 0 else Q(7,2) if b == i else 4
        return Q(w.count(0),3) * (base + 4*p)
    return 0


def check_layer(rows, cases, terminal=False, point=None):
    # Lift to integers for the repeated matrix-vector products. Compare
    # every skip and read/answer coordinate, including implicit zeroes.
    scale = lcm(*(x.denominator for r in rows for x in r.values()))
    table = [([(c*126+t, int(x*scale)) for (c, t), x in r.items()],
              int(scale*sum(verify_row(r).values()))) for r in rows]
    peak, total, seen = 0, Q(), set()
    for w, b, (den, dist), multiplicity in cases:
        got = defaultdict(int)
        prep = 0
        for label, weight in dist:
            seen.add(label)
            cells, ready = table[label]
            prep += weight*ready
            for key, value in cells:
                got[key] += value*weight
        tg, best = target(tuple(sorted(w + (b,) if terminal else w)))
        assert len(got) == len(tg)
        den *= scale
        for (c,t), v in tg.items():
            assert got[c*126+t]*v.denominator == den*v.numerator, (point, w, b, c, t)
        loss = best - Q(prep, den)
        wanted = expected_price(w, b, point) if terminal else 0
        assert 336*loss == wanted, (point, w, b, loss, wanted)
        total += multiplicity*loss
        peak = max(peak, loss)
    assert seen == set(range(len(rows)))
    if terminal:
        assert len(cases) == 3150 and sum(x[-1] for x in cases) == 5**7
        assert peak == Q(17,252) and total / 5**7 == Q(48,15625)


def numbering(contexts):
    # Rebuild the sparse variable index solely to decode the two delta files.
    # A branch may use a cell iff every possible past permits that cell.
    possible = {}
    for w, mu in contexts.items():
        for b in A:
            legal = set(target(tuple(sorted(w+(b,))))[0])
            for i in mu:
                for a in (-1, b):
                    if (i, a) in possible:
                        possible[i, a] &= legal
                    else:
                        possible[i, a] = legal.copy()
    names = [None]*179
    for (i,b), support in sorted(possible.items()):
        names.extend((i,b,c,t) for c,t in sorted(support))
        names.extend((i,b,-2,v) for v,cols in EXT.items() if support.issuperset(cols))
    assert len(names)+1 == 39177
    return names


def deltas(names, kind):
    raw = load("constrained/vsol1-" + kind + ".json")
    out = defaultdict(Counter)
    for k, x in raw.items():
        assert str(int(k)) == k and 179 <= int(k) < len(names)
        i,b,c,t = names[int(k)]
        out[i,b][c,t] += Q(x)
    return out


def restore(changes, owners, base):
    restored = {}
    for branch, shift in changes.items():
        j, prob = owners[branch]
        r = Counter(base[j])
        prep = Counter(prepared(r))
        for (c,t), x in shift.items():
            dx = x/(56*prob)
            if c == -2:
                prep[t] += dx
                for k in EXT[t]:
                    r[k] += dx
            else:
                r[c,t] += dx
        assert min(r.values()) >= 0 and min(prep.values(), default=0) >= 0
        restored[j] = dict(+r)
        assert verify_row(restored[j]) == dict(+prep)
    return restored


def relabel(p, contexts, owners, base, reps):
    # Recover the state action from distributions on ordered pasts. Check it
    # on the isolated rows. No symmetry of the other 185 rows is assumed.
    columns = [set() for _ in range(179)]
    for w, mu in contexts.items():
        for i, x in mu.items():
            columns[i].add((w, x))
    index = {frozenset(col): i for i,col in enumerate(columns)}
    assert len(index) == 179
    def move(w):
        return tuple(sorted(p[c] for c in w[:5])) + (p[w[5]],)
    state = [index[frozenset((move(w), x) for w,x in col)] for col in columns]
    assert len(set(state)) == 179
    ans = [YID[tuple(sorted(p[c] for c in y))] for y in Y]
    def symbol(c):
        return p[c] if c != -1 else c
    def image(r):
        return {(symbol(c), ans[t]): x for (c,t), x in r.items()}
    mapping = {}
    for (i,b), (j, weight) in owners.items():
        k, q = owners[state[i], symbol(b)]
        assert weight == q and image(base[j]) == base[k]
        mapping[j] = k
    for d, rep in enumerate(reps, 1):
        yield (p[1], p[d]), {mapping[j]: image(rep.get(j,base[j])) for j in mapping}




def affine_section(base, labels, family):
    # Symmetrize *within* each vertex, then remove the two-factor interaction.
    # This last operation has negative coefficients. Check positivity and
    # optimal preparation afresh, rather than infer them from convexity.
    sym = {point: {j: Counter() for j in labels} for point in product(I,repeat=2)}
    for (a,d), overrides in family:
        n = 6 if a==d else 2
        for j,r in overrides.items():
            sym[a,d][j].update({k:m/n for k,m in r.items()})
    out = {point: {} for point in sym}
    for j in sorted(labels):
        cells = set().union(*(set(o[j]) for o in sym.values()))
        def average(pairs):
            col = Counter()
            for pair in pairs:
                col.update(sym[pair][j])
            return Counter({k:v/len(pairs) for k,v in col.items()})
        assert dict(average(sym)) == base[j]
        left = {a: average([(a,d) for d in I]) for a in I}
        right = {d: average([(a,d) for a in I]) for d in I}
        for a,d in out:
            row = Counter({k:left[a][k]+right[d][k]-base[j].get(k,0) for k in cells})
            assert min(row.values())>=0
            out[a,d][j] = dict(+row)
            verify_row(out[a,d][j])
        for cols in EXT.values():
            assert any(all(o[j].get(k,0)==min(o[j].get(z,0) for z in cols)
                           for o in out.values()) for k in cols)
    return list(out.items())


def rectangular_identity(book, origin):
    # A two-way array is affine on the product iff all rectangular
    # differences vanish. Also check the barycenter is exactly the base.
    assert len(book)==16
    for j in origin:
        keys = set(origin[j]).union(*(set(o[j]) for o in book.values()))
        for k in keys:
            m = {key:o[j].get(k,0) for key,o in book.items()}
            assert sum(m.values()) == 16*origin[j].get(k,0)
            assert all(m[a,d]+m[1,1]==m[1,d]+m[a,1] for a,d in book)


def factor_audit(base, owners, family, t2, affine=False):
    # Derive the packet basis by inspection of its skip pivot and pure
    # read pivot. No assumption on how many copies of any symbol it uses.
    skip_index, pure_index = {}, {}
    for j, r in enumerate(base[:161]):
        pivot = [(y,x) for (c,y),x in r.items() if c==-1]
        if pivot:
            ((y,x),) = pivot
            assert y not in skip_index and j == y
            skip_index[y] = j, x
        else:
            ((v,x),) = prepared(r).items()
            assert x == 1 and v not in pure_index
            pure_index[v] = j
    assert len(skip_index)==126 and len(pure_index)==35
    groups = {45:1,34:2,27:3,21:4}
    plans, residues = [], []
    for overrides in [dict(enumerate(base))] + [o for _,o in family]:
        routing, residuals = {}, {}
        for i, g in groups.items():
            for b in (-1,)+I:
                if b==g:
                    continue
                j, x = owners[i,b]
                r = overrides[j]
                # Cancel mandatory skip pivots. Then extract the common old
                # histogram from what remains. A positive residual must be
                # a common normalized flexible read within the group.
                rem = Counter(r)
                weights = {}
                for (c,y), qty in r.items():
                    if c != -1:
                        continue
                    col, pivot = skip_index[y]
                    weights[col] = qty/pivot
                    for k, z in base[col].items():
                        rem[k] -= weights[col]*z
                assert min(rem.values()) >= 0
                for v,m in prepared(rem).items():
                    col = pure_index[v]
                    weights[col] = m
                    for k,z in base[col].items():
                        rem[k] -= m*z
                assert min(rem.values()) >= 0
                rem = dict(+rem)
                assert bool(rem) == (b != -1)
                if rem:
                    f = sum(m for (c,_),m in rem.items() if c==0)
                    assert f > 0
                    norm = {k:m/f for k,m in rem.items()}
                    assert not verify_row(norm) and all(c!=-1 for c,_ in norm)
                    h = 216+g
                    assert residuals.setdefault(h,norm) == norm
                    weights[h] = f
                assert min(weights.values())>0 and sum(weights.values())==1
                got, ready = Counter(), Counter()
                for col, w in weights.items():
                    src = base[col] if col<161 else residuals[col]
                    for k, m in src.items():
                        got[k] += w*m
                    for v, m in prepared(src).items():
                        ready[v] += w*m
                assert dict(got)==r and dict(ready)==prepared(r)
                routing[i,b] = {k:w*x for k,w in weights.items()}
        assert len(residuals)==4
        plans.append(routing)
        residues.append(residuals)
    if affine:
        for lst in (plans, residues):
            rectangular_identity({key:lst[t] for t,(key,_) in enumerate(family,1)},lst[0])
    variable = {branch for plan in plans for branch in plan if plan[branch]!=plans[0][branch]}
    assert variable == {(i,-1) for i in groups}, variable
    for branch in variable:
        assert all(set(plan[branch]) <= set(range(161)) for plan in plans)
    # Check that every residual also has a common minimizing letter for every
    # old histogram (otherwise mixing zero-preparation rows could create mass).
    for g in I:
        for cols in EXT.values():
            assert any(all(col not in rs[216+g] for rs in residues) for col in cols)
    for count in (209,205):
        deleted = {owners[branch][0] for branch in plans[0] if count==205 or branch[1]!=-1}
        live = set(range(221))-deleted
        assert len(live)==count
        for plan in plans:
            reached = set()
            for i, routes in enumerate(t2):
                for b, dest in routes.items():
                    new = plan[i,b] if (i,b) in plan and (count==205 or b!=-1) else dest
                    assert sum(new.values()) == sum(dest.values())
                    reached.update(new)
            assert reached == live
        full = [dict(enumerate(base))]+[o for _,o in family]
        varying = {j for j in live if j < 217 and j >= 185 and
                   any(o[j] != base[j] for o in full)}
        varying.update(j for j in range(217,221) if any(rs[j]!=residues[0][j] for rs in residues))
        print("PASS",count,"labels, all reached, varying rows",len(varying),
              "varying transitions", sorted(variable) if count==205 else [])
    print("New residual edge probabilities",
          sorted({str(plan[i,b][216+groups[i]]) for plan in plans for i,b in plan if b!=-1}))


def main():
    orig = load("exact/data/machine179.json")["layers"]
    tiny = load("constrained/tiny4.json")
    assert tiny["k"] == 5
    first, mid, base_raw = tiny["layers"]
    assert [len(g) for g in tiny["layers"]] == [126,179,217]
    assert first == orig[0]
    assert [decode(r) for r in mid] == [decode(r) for r in orig[1]]
    rows1, t1 = zip(*(split(r,179) for r in first))
    rows2, t2 = zip(*(split(r,217) for r in mid))
    base = [decode(r) for r in base_raw]
    counts = Counter(tuple(sorted(w)) for w in product(A, repeat=5))
    contexts, c1, c2, c3 = {}, [], [], []
    for h, n in counts.items():
        start = {YID[h]: Q(1)}
        c1.append((h, None, pack(start), n))
        for a in A:
            w = h+(a,)
            mu = advance(start,t1,a)
            contexts[w] = mu
            c2.append((w, None, pack(mu), n))
            for b in A:
                c3.append((w, b, pack(advance(mu,t2,b)), n))
    assert len(c1) == 126 and len(c2) == 630
    check_layer(rows1,c1)
    check_layer(rows2,c2)
    check_layer(base,c3,True)
    print("PASS complete six-letter laws, earlier losses and tiny4 center", flush=True)
    incoming = defaultdict(list)
    for i, routes in enumerate(t2):
        for b, dest in routes.items():
            for j, x in dest.items():
                incoming[j].append(((i,b), x))
    isolated = {j for j, edges in incoming.items() if len(edges)==1}
    assert isolated == set(range(185,217))
    owners = {}
    for j in isolated:
        ((i,b),x), = incoming[j]
        assert t2[i][b] == {j:x}
        owners[i,b] = j,x
    names = numbering(contexts)
    reps = [restore(deltas(names,kind), owners, base) for kind in ("same","different")]
    vertices = {}
    family = []
    for perm in permutations(I):
        for vertex, rows in relabel((0,)+perm, contexts,owners,base,reps):
            vertices.setdefault(vertex, rows)
            family.append((vertex, rows))
    assert set(vertices) == set(product(I,repeat=2))
    variants = {tuple(tuple(sorted(o[j].items())) for j in sorted(isolated))
                for _,o in family}
    print("Distinct terminal tables under the 48 relabelings:",len(variants))
    assert len(variants) == 48
    changed = set()
    for vertex, overrides in family:
        rows = [overrides.get(j,r) for j,r in enumerate(base)]
        changed.update(j for j,r in enumerate(rows) if r != base[j])
        check_layer(rows,c3,True,vertex)
    assert changed == isolated
    print("PASS 48 tables for 16 vertices, 3150 cases each, all labels reached, exact profiles,",
          "peak 17/252, mean 48/15625, changed labels 185..216", flush=True)

    # Concavity of minimum alone would not give the needed equality.
    # Require a simultaneous minimizing letter for every relabeling and the center.
    sizes = Counter()
    active = positive = 0
    for j in sorted(changed):
        for v, cols in EXT.items():
            common = set(A)
            used = prep = False
            for row in [base[j]] + [o[j] for _,o in family]:
                xs = [row.get(k, 0) for k in cols]
                low = min(xs)
                used |= any(xs)
                prep |= low > 0
                common &= {c for c in A if xs[c] == low}
            assert common, (j, v)
            sizes[len(common)] += 1
            active += used
            positive += prep
    print("PASS common minimizing letters, size histogram",sorted(sizes.items()),
          "nonempty",active,"sometimes preparable",positive)
    # A profile-level barycenter need not recover each original row.
    for group in (list(vertices.values()), [o for _,o in family]):
        diff = []
        for j in sorted(changed):
            avg = Counter()
            for overrides in group:
                avg.update(overrides[j])
            if dict(avg) != {k: len(group)*x for k,x in base[j].items()}:
                diff.append(j)
        print("Uniform average over",len(group),"differs from tiny4 at labels",diff)
    for same in (True,False):
        group = [o for (a,d),o in family if (a==d)==same]
        diff = []
        for j in sorted(changed):
            avg = Counter()
            for overrides in group:
                avg.update(overrides[j])
            if dict(avg) != {k: len(group)*x for k,x in base[j].items()}:
                diff.append(j)
        print("Orbit separately, same =",same,", differences",diff)
    factor_audit(base, owners, family, t2)
    signed = affine_section(base, changed, family)
    rectangular_identity(dict(signed), {j:base[j] for j in changed})
    for vertex, overrides in signed:
        rows = [overrides.get(j,r) for j,r in enumerate(base)]
        check_layer(rows,c3,True,vertex)
    print("PASS affine parameterization: 16 new vertices, exact preparation and center")
    factor_audit(base, owners, signed, t2, affine=True)
    print("All checks passed.")


if __name__ == "__main__":
    main()
