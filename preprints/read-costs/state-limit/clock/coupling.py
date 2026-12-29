"""Independent finite-witness audit. No code imported from the submission."""
import hashlib
import json
import re
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
CLOCK = HERE
NAMES = ("small3", "small4", "machine179", "single181", "weighted181")


def require(ok, *info):
    if not ok:
        raise ValueError(info)


def no_dupes(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "duplicate key")
    return d


def parse(raw):
    obj = json.loads(raw, object_pairs_hook=no_dupes)
    require(set(obj) == {"k", "layers"}, "root")
    k, rows = obj["k"], obj["layers"]
    require(type(k) is int and k in (3, 4, 5), "K")
    require(type(rows) is list and len(rows) == 3, "layer count")
    require(all(type(L) is list and L for L in rows), "empty layer")
    size = comb(2 * k - 1, k)
    require(len(rows[0]) == size, "initial size")
    scales = []
    for t, layer in enumerate(rows):
        D = 1
        fields = {"skip", "read"} | ({"next_skip", "next_read"} if t < 2 else set())
        for q, r in enumerate(layer):
            require(type(r) is dict and set(r) == fields, "fields", t, q)
            for key, x in r.items():
                bound = len(rows[t + 1]) if key.startswith("next") else size
                if key.endswith("read"):
                    require(type(x) is list and len(x) == k, "read arity")
                for m in (x if key.endswith("read") else [x]):
                    require(type(m) is dict, "measure type")
                    for i, v in m.items():
                        require(re.fullmatch("0|[1-9][0-9]*", i) and int(i) < bound, "index")
                        require(type(v) is str and re.fullmatch("[1-9][0-9]*(/[1-9][0-9]*)?", v), "probability")
                        D = lcm(D, Fraction(v).denominator)
        scales.append(D)
        for r in layer:
            for x in r.values():
                for m in (x if type(x) is list else [x]):
                    ints = {int(i): int(Fraction(v) * D) for i, v in m.items()}
                    m.clear()
                    m.update(ints)
    return k, rows, scales


def extend(u, i):
    return u[:i] + (u[i] + 1,) + u[i+1:]


def hist(word, k):
    return tuple(word.count(i) for i in range(k))


def couple(r, D, ans, k, terminal):
    """Build the actual plan for preparing before i, then observing i if read.
    Every entry is an unconditional numerator with common denominator D.
    Reconstruct stop and transition laws from the joint atoms, using *only*
    the resulting marginals below this function.
    """
    s = sum(r["skip"].values())
    require(0 <= s <= D, "skip mass")
    stripped = []
    for i, rr in enumerate(r["read"]):
        require(sum(rr.values()) == D - s, "read mass")
        old = {}
        for j, mass in rr.items():
            y = ans[j]
            require(y[i] > 0, "read missing letter", i, y)
            old[y[:i] + (y[i] - 1,) + y[i+1:]] = mass
        stripped.append(old)
    u_set = set().union(*stripped)
    common = {u: m for u in u_set if (m := min(d.get(u, 0) for d in stripped))}
    p = sum(common.values())
    prepared, actions, atoms = [], [], 0
    for i, old in enumerate(stripped):
        post = {extend(u, i): a - common.get(u, 0) for u, a in old.items() if a > common.get(u, 0)}
        prepared.append({u for u in u_set if extend(u, i) in post})
        stop_s, stop_p, stop_r, nxt = (Counter() for _ in range(4))
        for skip in (True, False):
            mass = s if skip else D - s
            law = [(stop_s, {ans[j]: a for j, a in r["skip"].items()})] if skip else [
                (stop_p, {extend(u, i): a for u, a in common.items()}), (stop_r, post)]
            trans = ({None: mass} if mass else {}) if terminal else (
                r["next_skip"] if skip else r["next_read"][i])
            require(sum(trans.values()) == mass, "continuation mass")
            # Product coupling. Joint probability for an atom = a*b/(mass*D).
            # Draw prepared u before i. Successor depends on the decision and i
            # (skip ignores i) and is conditionally independent of u and answer.
            successor = Counter()
            for out, table in law:
                for y, a in table.items():
                    for j, b in trans.items():
                        require(a > 0 and b > 0 and mass > 0, "atom")
                        atoms += 1
                        out[y] += a * b
                        successor[j] += a * b
                require(out == {y: a * mass for y, a in table.items()}, "atom stop")
                for y in out:
                    out[y] //= mass
            require(successor == {j: b * mass for j, b in trans.items()}, "atom continuation")
            for j, v in successor.items():
                nxt[j] += v // mass
        require(stop_p.total() == p, "preparation total")
        require(stop_p + stop_r == {ans[j]: a for j, a in r["read"][i].items()}, "coupling read")
        require(nxt.total() == D, "successor sum")
        actions.append((stop_s, stop_p, stop_r, nxt))
    require(not set.intersection(*prepared), "unused possible preparation")
    return actions, atoms


@cache
def choose(z, k):
    """Count histogram multiplicities by group, keeping all positions distinct."""
    return {u: prod(comb(n, b) for n, b in zip(z, u))
            for u in product(*(range(n + 1) for n in z)) if sum(u) == k}


@cache
def target(z):
    k = len(z)
    one = (1,) * k
    F = min(prod(z[:i] + z[i+1:]) for i in range(k))
    den = comb(sum(z) + 1, k)
    common = Counter(choose(z, k))
    if F:
        common[one] += F
    prep = comb(sum(z), k-1) - k * F
    old = choose(z, k-1)
    read = []
    for i in range(k):
        rr = Counter({extend(u, i): a for u, a in old.items()})
        if F:
            rr[one] -= F
            if rr[one] == 0:
                del rr[one]
        require(all(a > 0 for a in rr.values()), "negative read")
        require(common + rr == choose(extend(z, i), k), "full target")
        require(common.total() + rr.total() == den, "target total")
        read.append(rr)
    return den, common, read, prep


def same(got, g, expected, d):
    return (got.keys() == expected.keys()
            and all(a * d == expected[y] * g for y, a in got.items()))


def audit(raw, mutate=None):
    k, rows, D = parse(raw)
    if mutate:
        mutate(rows)
    alphabet = range(k)
    # First K always read. Group all K^K ordered words by the exact sorted
    # tuple, retaining multiplicities solely to count exhaustive coverage.
    roots = Counter(tuple(sorted(w)) for w in product(alphabet, repeat=k))
    initial = sorted(roots)
    ans = tuple(hist(w, k) for w in initial)
    require(len(ans) == len(set(ans)) == len(rows[0]), "answer order")
    actions, atom_count = [], []
    for t, layer in enumerate(rows):
        built = [couple(r, D[t], ans, k, t == 2) for r in layer]
        actions.append([a for a, _ in built])
        atom_count.append(sum(c for _, c in built))
    reachable = [set() for _ in rows]
    signatures = [Counter() for _ in rows]
    sums = Counter()
    reps, words = [0]*3, [0]*3
    example = {}
    worst_by_type = Counter()

    def visit(t, word, z, law, weight, running, copies):
        reachable[t].update(law)
        require(law.total() == weight and all(v > 0 for v in law.values()), "path mass")
        den, skip, read, opt = target(z)
        total = weight * D[t]
        p0 = None
        for i in alphabet:
            S, P, R, nextlaw = (Counter() for _ in range(4))
            for q, w in law.items():
                for out, m in zip((S, P, R, nextlaw), actions[t][q][i]):
                    for y, a in m.items():
                        out[y] += a * w
            require(same(S, total, skip, den), "skip replay", word, i)
            require(same(P + R, total, read[i], den), "read replay", word, i)
            require(nextlaw.total() == total, "next law")
            require(p0 is None or P.total() == p0, "preparation depends on letter")
            p0 = P.total()
            gap = Fraction(opt, den) - Fraction(p0, total)
            require(gap >= 0, "negative gap", word, i)
            cumulative = running + gap
            signatures[t][gap] += copies
            reps[t] += 1
            words[t] += copies
            if t < 2:
                visit(t+1, word+(i,), extend(z, i), nextlaw, total, cumulative, copies)
            else:
                sums[cumulative] += copies
                example.setdefault(cumulative, dict(word="".join(map(str, word+(i,))),
                    counts=z, full=str(Fraction(opt, den)), actual=str(Fraction(p0, total))))
                worst_by_type[(cumulative, tuple(sorted(z, reverse=True)))] += copies

    for j, w in enumerate(initial):
        visit(0, w, ans[j], Counter({j: 1}), 1, Fraction(0), roots[w])
    sizes = [len(L) for L in rows]
    require(words == [k**(k+1+t) for t in range(3)], "missing words")
    require(all(used == set(range(n)) for used, n in zip(reachable, sizes)), "unreachable")
    top = max(sums)
    return dict(k=k, sizes=sizes, width=max(sizes), reachable=list(map(len, reachable)),
                layer_denominators=D, atom_counts=atom_count, stops_checked=reps, words_covered=words,
                min_per_step=[str(min(s)) for s in signatures], max_per_step=[str(max(s)) for s in signatures],
                worst_sum=str(top), maximizers=sums[top], example=example[top],
                worst_types={"".join(map(str, z)): cnt for (v,z),cnt in sorted(worst_by_type.items()) if v == top},
                distinct_total_losses=len(sums))


def digest(b):
    return hashlib.sha256(b).hexdigest()


def control(raw, name, mutate, reason):
    try:
        audit(raw, mutate)
    except ValueError as e:
        require(e.args[0][0] == reason, "unexpected rejection", str(e))
        return {"mutation": name, "detected": str(e)}
    raise RuntimeError("missed mutation " + name)


def run():
    report = {"checker_sha256": digest(Path(__file__).read_bytes()),
              "definition_sha256": digest((CLOCK / "CHALLENGE.md").read_bytes()),
              "machines": {}}
    raw_data = {name: (CLOCK / (name + ".json")).read_bytes() for name in NAMES}
    for name, raw in raw_data.items():
        report["machines"][name] = dict(sha256=digest(raw), **audit(raw))

    def change_skip(R):
        R[0][0]["next_skip"] = {1: sum(R[0][0]["next_skip"].values())}

    def change_read(R):
        rr = R[0][0]["next_read"]
        rr[0], rr[1] = rr[1], rr[0]

    def change_answer(R):
        R[0][0]["read"][0] = {1: sum(R[0][0]["read"][0].values())}

    report["controls"] = [control(raw_data["small3"], message, variant, expect) for message, variant, expect in (
        ("redirect whole first next_skip 0 -> 1", change_skip, "skip replay"),
        ("exchange first next_read columns 0 and 1", change_read, "skip replay"),
        ("change first read answer 000 to 001 for letter 0", change_answer, "read replay"))]
    return report


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
