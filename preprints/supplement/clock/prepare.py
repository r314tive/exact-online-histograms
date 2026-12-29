"""Verify the extra cost of preparing the old part of a read.

Pure Python, no optimization solver. The reference law is computed by
omitting labelled positions from the actual prefix. The construction uses
only the masked history. Units for final rows are 1 / binom(K+3,K).
"""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce, lru_cache
from itertools import combinations, product
from math import comb, factorial
from operator import and_

S, P = "skip", "prepare"


def counts(k):
    """One representative of each histogram under alphabet permutations."""
    def parts(n, bound):
        if not n:
            yield ()
        else:
            for a in range(min(n, bound), 0, -1):
                for rest in parts(n-a, a):
                    yield (a,)+rest
    for p in parts(k, k):
        yield (0,)*(k-len(p))+p


def change(w, i, step=1):
    z = list(w)
    z[i] += step
    assert min(z) >= 0
    return tuple(z)


def choose(z, n):
    """Each choice of omitted positions has weight one."""
    letters = tuple(i for i, t in enumerate(z) for _ in range(t))
    out = Counter()
    for omitted in combinations(range(len(letters)), len(letters)-n):
        y = list(z)
        for t in omitted:
            y[letters[t]] -= 1
        out[tuple(y)] += 1
    assert out.total() == comb(len(letters), n)
    return out


@lru_cache(maxsize=256)
def target(z):
    """Optimal stop measure in binomial units, before applying a read."""
    k = len(z)
    laws = [choose(change(z, c), k) for c in range(k)]
    skip = reduce(and_, laws)
    # First remove the common skip measure. Then remove the revealed
    # letter itself. The old part must be a nonnegative vector.
    reads = [Counter({change(y, c, -1): w for y, w in (law-skip).items()})
             for c, law in enumerate(laws)]
    assert len({r.total() for r in reads}) == 1
    return skip, reads, reduce(and_, reads)


def scale(q, weight):
    assert q.total() >= weight >= 0
    return Counter({y: Q(weight, q.total())*n for y, n in q.items() if n and weight})


def independent(row, c):
    """Combine the committed old part and the contingent old part for c."""
    return Counter({w: n for (act, w), n in row.items() if act == P}) + Counter(
        {w: n for (act, w), n in row.items() if act == c})


def split(row, k, mass):
    skip = Counter({y: n for (t, y), n in row.items() if t == S})
    prep = Counter({y: n for (t, y), n in row.items() if t == P})
    read = [independent(row, c) for c in range(k)]
    assert all(n >= 0 for n in row.values())
    assert all(skip.total()+r.total() == mass for r in read)
    assert prep == reduce(and_, read)
    return skip, read, prep


def previous(h):
    """Follow both early steps, keeping only genuinely observed letters."""
    k = len(h)
    u = (1,)*k
    reached = {(): Counter({((), h): 1})}
    for t in (1, 2):
        layer = {}
        for past, states in reached.items():
            z = h
            for i in past:
                z = change(z, i)
            s, r, p = target(z)
            for x in range(k):
                next_states, sk, rd, committed = (Counter() for _ in range(4))
                for (hist, q), weight in states.items():
                    w = weight*(t+int(q == u))
                    next_states[hist+(None,), q] += w
                    sk[q] += w
                    for i, mult in enumerate(q):
                        if not mult or (q == u and i == x):
                            continue
                        old = change(q, i, -1)
                        rd[old] += weight*mult
                        if q != u:
                            committed[old] += weight*mult
                        next_states[hist+(x,), change(old, x)] += weight*mult
                for out, ref in [(sk, s), (rd, r[x]), (committed, p)]:
                    assert out == Counter({y: factorial(t)*n for y, n in ref.items()})
                layer[past+(x,)] = next_states
        reached = layer
    masses = {}
    for states in reached.values():
        sizes = Counter()
        for (hist, q), weight in states.items():
            sizes[hist] += weight
        for obs, weight in sizes.items():
            # Same event weight for inputs indistinguishable through this history.
            v = Q(weight*(k+3), 6)
            assert masses.setdefault(obs, v) == v
    return masses


def pools(h, v=None):
    """Return ordinary skip and prepared terms excluding the special U_i."""
    k = len(h)
    special = Counter()
    g = Counter()
    for tag, n in ((S, k), (P, k-1)):
        for y, amount in choose(h, n-int(v is not None)).items():
            w = y if v is None else change(y, v)
            if tag == P and max(w) == 1:
                special[tag, w] += amount
            else:
                g[tag, w] += amount
    assert g.total()+special.total() == (k+1 if v is None else comb(k+1, 2))
    return g, special


def variable(k, excluded, weight):
    """The mass is selected before c. Only the response depends on c."""
    u = (1,)*k
    q = Counter()
    for c in range(k):
        choices = [i for i in range(k) if i not in (c, excluded)]
        for i in choices:
            q[c, change(u, i, -1)] = Q(weight, len(choices))
    return +q


def partial(h):
    k = len(h)
    u = (1,)*k
    d = Q((k-1)*max(6-k, 0), 6)
    if h == u:
        M = Q((k-1)*(k+3), 3)
        out = {(None, None): Counter({(S, u): 4})+variable(k, None, k-1)}
        for v in range(k):
            g, _ = pools(h, v)
            assert g.pop((S, u)) == 1
            assert g.total() == comb(k, 2)
            row = scale(g, M-d)+variable(k, v, d)
            out[v, None] = out[None, v] = row
        return out
    p, X, W = Q(k+3, 3), Q(k*(k+3), 6), Q((k+1)*(k+3), 3)
    g0, _ = pools(h)
    ss = scale(g0, p)
    out = {(None, None): ss}
    for v in range(k):
        g, special = pools(h, v)
        out[None, v] = scale(g, X)
        if h.count(0) >= 2:
            assert len(special) <= 1 and special.total() <= 4
            add = Counter({y: min(2, n) for y, n in special.items()})
            out[v, None] = scale(g + add + (g0-ss), 2*X)
        elif h[v]:
            assert special.total() <= 2
            out[v, None] = scale(g+special, 2*X)
        else:
            # One hole v, one double j. Scale the flexible atom separately
            # from the common atoms to give it total mass K-1.
            j = h.index(2)
            base = g + (g0-ss) + Counter({(S, u): 2})
            alpha = Q(W-d, base.total()+k-1)
            assert 0 < alpha <= 1
            out[v, None] = (scale(base, alpha*base.total())
                            + variable(k, None, alpha*(k-1)) + variable(k, j, d))
    return out


def check(h):
    k = len(h)
    u = (1,)*k
    bound = Q((k-1)**2 * max(6-k, 0), 3*(k-2))
    masses = previous(h)
    table = {obs: split(row, k, masses[obs]) for obs, row in partial(h).items()}
    assert len(table) == 2*k+1 and len(masses) == (k+1)**2
    worst = 0
    diag = 0
    for a, b in product(range(k), repeat=2):
        z = change(change(h, a), b)
        sk, rd, ideal = target(z)
        rows = [table[t] for t in [(None, None), (a, None), (None, b)]]
        hidden_s = sum((s for s, _, _ in rows), Counter())
        hidden_p = sum((p for _, _, p in rows), Counter())
        assert hidden_s <= sk and hidden_p <= ideal
        known_s = sk - hidden_s
        known_r = []
        for c in range(k):
            spent = sum((r[c] for _, r, _ in rows), Counter())
            # Test domination before Counter subtraction, which would clip negatives.
            assert spent <= rd[c], (h, a, b, c, spent-rd[c])
            rest = rd[c]-spent
            assert known_s.total()+rest.total() == masses[a, b] > 0
            assert known_s+hidden_s == sk and rest+spent == rd[c]
            known_r.append(rest)
        known_p = reduce(and_, known_r)
        done = known_p+hidden_p
        assert done <= ideal
        loss = ideal.total()-done.total()
        assert 0 <= loss <= bound, (h, a, b, loss, bound)
        if h == u and a == b:
            assert loss == bound
            diag += 1
        if h != u:
            assert loss <= bound/2
        if h.count(0) >= 2:
            assert loss == 0
        worst = max(worst, loss)
    assert diag == (k if h == u else 0)
    return Q(worst, comb(k+3, k))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(3, 9):
        losses = [check(h) for h in counts(k)]
        answer = {3: Q(1, 5), 4: Q(3, 35), 5: Q(2, 63)}.get(k, 0)
        assert max(losses) == answer
        print("PASS preparation K", k, "initial shapes", len(losses),
              "terminal words", len(losses)*k**3, "worst loss", answer, flush=True)

