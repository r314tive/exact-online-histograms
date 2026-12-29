"""Write the small machine as a portable challenge file on standard output."""
import json
import sys
from itertools import combinations_with_replacement
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import finite


def build(k):
    assert 3 <= k <= 5
    initial = [tuple(w.count(i) for i in range(k))
               for w in combinations_with_replacement(range(k), k)]
    index = {x: j for j, x in enumerate(initial)}
    labels = initial
    layers = []
    for t, kernel in enumerate(finite.kernels(k)):
        next_index = {}
        layer = []
        for state in labels:
            row = {}
            for c in range(k):
                if t < 2:
                    items = zip(kernel(state, c), ("", "next_"), (index, next_index))
                else:
                    items = [(kernel(state, c), "", index)]
                for law, prefix, lookup in items:
                    skip = {}
                    read = {}
                    for (act, key), q in law.items():
                        assert act in (finite.S, finite.R)
                        if prefix:
                            lookup.setdefault(key, len(lookup))
                        dest = skip if act == finite.S else read
                        assert q >= 0
                        if q:
                            dest[str(lookup[key])] = str(q)
                    assert row.setdefault(prefix+"skip", skip) == skip
                    row.setdefault(prefix+"read", []).append(read)
            layer.append(row)
        labels = list(next_index)
        layers.append(layer)
    return {"k": k, "layers": layers}


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2 or sys.argv[1] not in ("3", "4", "5"):
        raise SystemExit("Use python3 -IBS export.py 5 > candidate.json")
    print(json.dumps(build(int(sys.argv[1])), separators=(",", ":"), sort_keys=True))

