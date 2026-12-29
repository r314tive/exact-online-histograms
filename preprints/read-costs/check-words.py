"""Check the three five-letter machines in the README on every ordered word.

Use integer coefficients. For a past w let H_j(w) count histograms of all
j-subsets of its positions. Appending x gives H_j(wx) = H_j(w) + x H_{j-1}(w),
where x adds one copy of the letter. At a stop after n > 5 letters the target
law has numerator H_5(wx) and denominator binom(n, 5).

The skip measure cannot exceed any of the five target laws. Their pointwise
minimum is attainable with full knowledge of w. Take H_5(w), then add the
common part of x H_4(w) over the five choices of x. The only possible common
histogram is 01234, since it must contain every letter. Its extra coefficient
is the least count in H_4(w) of the five ways to omit one letter from 01234.

This cross-check covers the read minimum and answer law. Use challenge.py
for the separate preparation deficit and for checking other machines.
SPDX-License-Identifier: MIT
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, lcm
from pathlib import Path
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LETTERS = "01234"
HIST = ["".join(w) for w in combinations_with_replacement(LETTERS, 5)]
INDEX = {h: i for i, h in enumerate(HIST)}
OMISSIONS = [LETTERS.replace(x, "") for x in LETTERS]


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate key")
    return result


def layer(rows, next_width):
    """Clear denominators once per layer. Store unconditional masses."""
    scale = lcm(*(Fraction(t).denominator for row in rows for v in row.values()
                  for dist in ([v] if isinstance(v, dict) else v) for t in dist.values()))

    def masses(dist, keys):
        assert type(dist) is dict
        for key, value in dist.items():
            i = int(key)
            assert str(i) == key and 0 <= i < len(keys)
            assert re.fullmatch(r"[1-9][0-9]*(?:/[1-9][0-9]*)?", value)
            amount = scale * Fraction(value)
            assert amount.denominator == 1
            yield keys[i], amount.numerator

    def laws(row, prefix, keys):
        skip = tuple(masses(row[prefix + "skip"], keys))
        need = scale - sum(v for _, v in skip)
        reads = row[prefix + "read"]
        assert type(reads) is list and len(reads) == 5
        result = {}
        for x, dist in zip(LETTERS, reads):
            read = tuple(masses(dist, keys))
            assert sum(v for _, v in read) == need
            result[x] = skip + read
        return need, result

    table = []
    fields = {"skip", "read"}
    if next_width:
        fields.update(("next_skip", "next_read"))
    for row in rows:
        assert row.keys() == fields
        cost, answer = laws(row, "", HIST)
        step = None
        if next_width:
            continuing, step = laws(row, "next_", range(next_width))
            assert cost == continuing
        table.append((cost, answer, step))
    return scale, table


def extend(counts, smaller, x):
    result = counts.copy()
    for h, n in smaller.items():
        key = "".join(sorted(h + x))
        result[key] = result.get(key, 0) + n
    return result


def mixture(states, rows, column, x):
    result = defaultdict(int)
    for i, p in states.items():
        for key, q in rows[i][column][x]:
            result[key] += p * q
    return result


def check(layers, widths):
    assert [len(row) for row in layers] == list(widths)
    tables = [layer(rows, size) for rows, size in zip(layers, (*widths[1:], 0))]
    visits = [0] * 9
    reached = [set() for _ in tables]

    def visit(word, counts, states, denom):
        n = len(word) + 1
        if n <= 5:
            # Read the first five letters and retain the running histogram.
            for x in LETTERS:
                h = "".join(sorted(word + x))
                updated = [counts[0]]
                for j in range(1, n + 1):
                    prev = counts[j] if j < n else {}
                    updated.append(extend(prev, counts[j - 1], x))
                assert updated[n] == {h: 1}
                visits[n] += 1
                start = {INDEX[h]: 1} if n == 5 else None
                visit(word + x, updated, start, 1)
            return

        scale, rows = tables[n - 6]
        assert sum(states.values()) == denom
        reached[n - 6].update(states)
        denom *= scale
        choices = comb(n, 5)
        skip = comb(n - 1, 5) + min(counts[4].get(h, 0) for h in OMISSIONS)
        reads = sum(p * rows[i][0] for i, p in states.items())
        if reads * choices != (choices - skip) * denom:
            raise ValueError(f"wrong read probability after {word}")
        for x in LETTERS:
            target = extend(counts[5], counts[4], x)
            answer = mixture(states, rows, 1, x)
            if answer.keys() != target.keys() or any(
                answer[h] * choices != c * denom for h, c in target.items()
            ):
                raise ValueError(f"wrong answer on {word + x}")
            visits[n] += 1
            if n < 8:
                updated = [counts[0]] + [
                    extend(counts[j], counts[j - 1], x) for j in range(1, 5)
                ] + [target]
                visit(word + x, updated, mixture(states, rows, 2, x), denom)

    visit("", [{"": 1}], None, 1)
    assert visits[1:] == [5 ** j for j in range(1, 9)]
    assert tuple(map(len, reached)) == widths
    return sum(visits)


def main():
    if not __debug__ or sys.version_info < (3, 11) or len(sys.argv) != 1:
        raise SystemExit("Run python3 -IBS check-words.py with CPython 3.11 or later")
    reference = subprocess.check_output(
        [sys.executable, "-IBS", "export.py", "5"], cwd=HERE.parent / "supplement/clock"
    )
    folder = HERE / "state-limit/clock"
    for data, widths in [
        ((folder / "machine179.json").read_bytes(), (126, 179, 176)),
        ((folder / "weighted181.json").read_bytes(), (126, 181, 171)),
        (reference, (126, 281, 206)),
    ]:
        doc = json.loads(data, object_pairs_hook=unique)
        assert doc.keys() == {"k", "layers"} and type(doc["k"]) is int and doc["k"] == 5
        count = check(doc["layers"], widths)
        print("PASS", count, "nonempty ordered words, all read minima, layers", widths, flush=True)


if __name__ == "__main__":
    main()
