"""Optional compact all-depth controller. Run with python3 -IBS tests/notes/compact.py."""
from itertools import combinations_with_replacement
from pathlib import Path
import runpy

# Load the independent target, edge helpers and word checks. No import-path changes.
globals().update({k: v for k, v in runpy.run_path(str(Path(__file__).with_name("controllers.py"))).items()
                  if not k.startswith("__")})

UNIT2 = ("right", ONE, ONE)


def fold(s):
    if s[0] in ("first", "wait") and not s[-1]:
        return SINK
    if s[0] == "pair":
        return ("pair", *sorted(s[1:]))
    if s[0] == "right":
        return SINK if ZERO in s[1:] else ("right", *sorted(s[1:]))
    return s


def compact_states(k):
    for i in range(k + 1):
        yield ("search", i)
        for c in bit:
            yield ("clock", i, c)
            if i < k:
                yield ("wait", i, c, 1)
                for f in (ID, NEG, ONE):
                    yield ("first", i, c, f)
    for f in maps:
        yield ("last", f)
    for pair in combinations_with_replacement(maps, 2):
        yield ("pair", *pair)
    for pair in combinations_with_replacement((NEG, ID, ONE), 2):
        yield ("right", *pair)


def compact_terminal(k, s):
    if s[0] == "clock":
        return Q(2 * s[2])
    if s[0] == "right":
        return Q(2 * evaluate(s[1], 0) * evaluate(s[2], 0))
    return terminal(k, "shift", s)


def compact_row(k, s, ch):
    if s[0] == "search" and ch == 2:
        i = s[1]
        p = Q(1, 4**(k-i))
        return [(UNIT2, p/2), (SINK, (1-p)/2), (("clock", i, 0), Q(1, 2))]
    if s[0] == "pair" and ch == 2:
        a, b = evaluate(s[1], 0), evaluate(s[2], 0)
        if a == b:
            return [(UNIT2, Q(1, 2)), (("clock", k, a), Q(1, 2))]
        return [(t, Q(1, 4)) for t in (SINK, UNIT2, ("clock", k, 0), ("clock", k, 1))]
    if s[0] == "clock":
        if s[1]:
            return [(("clock", s[1]-1, s[2]), Q(1))]
        f = g = NEG if s[2] else ID
    elif s[0] == "right":
        f, g = s[1], s[2]
    else:
        return [(fold(t), w) for t, w in transition(k, "shift", s, ch)]
    d = int(ch == 1)
    return [(fold(("right", i, j)), Q(1, 4))
            for i, j in product(maps_after(f, d), maps_after(g, d))]


def compact_shift(k, mode):
    assert mode == "shift"
    states = set(compact_states(k))
    assert len(states) == 11*k+23
    stop = {s: compact_terminal(k, s) for s in states}
    assert all(0 <= z <= 2 for z in stop.values())
    edges = {}
    for s, a in product(states, A):
        raw = compact_row(k, s, a)
        assert all(w >= 0 and t in states for t, w in raw), (s, a, raw)
        assert sum(w for _, w in raw) == 1
        edges[s, a] = [(t, 4*w.numerator, w.denominator) for t, w in raw if w]
    post = ("wait", "last", "clock", "right")
    for s in states:
        assert edges[s, 3] == edges[s, 4] == edges[s, 0]
        if s[0] in post:
            assert edges[s, 2] == edges[s, 0]
            assert all(t[0] in post for a in A for t, _, _ in edges[s, a])
        assert all(t[0] in post for t, _, _ in edges[s, 2])
    reachable, todo = set(), [START]
    while todo:
        s = todo.pop()
        if s in reachable:
            continue
        reachable.add(s)
        todo.extend(t for a in A for t, _, _ in edges[s, a] if t not in reachable)
    return edges, stop, len(reachable), len(reachable)


if __name__ == "__main__":
    for cutoff in range(5):
        check(cutoff, "shift", compact_shift)
    print("PASS")
