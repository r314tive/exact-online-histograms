"""Generate three witnesses in memory, read them back and challenge mutations."""
from copy import deepcopy
from fractions import Fraction as Q
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from challenge import decode, validate
from export import build


def negative(doc, expected):
    try:
        validate(doc)
    except ValueError as failure:
        assert expected in str(failure), (expected, failure)
        return
    raise AssertionError("an invalid change was accepted")


def mutate(base):
    bad = deepcopy(base)
    first = bad["layers"][0][0]
    first["next_skip"] = {"0": "1"}
    first["next_read"] = [{}, {}, {}]
    negative(bad, "decision depends on stopping")
    bad = deepcopy(base)
    bad["layers"][0][0]["skip"] = {"1": "1/4"}
    negative(bad, "skip law")
    bad = deepcopy(base)
    bad["layers"][0][0]["read"][1] = {"0": "3/4"}
    negative(bad, "read answer omits current letter")
    bad = deepcopy(base)
    bad["layers"][0][0]["read"][1] = {"1": 0.75}
    negative(bad, "positive integer or rational")
    bad = deepcopy(base)
    # Alter only the destination distribution. Keep all row totals
    # and immediate answer probabilities intact.
    first = bad["layers"][0][0]
    i, j = first["next_read"][1], first["next_read"][2]
    assert i != j
    first["next_read"][1], first["next_read"][2] = j, i
    negative(bad, "law")
    try:
        decode('{"k":3,"k":4}')
    except ValueError as e:
        assert "duplicate" in str(e)
    else:
        raise AssertionError("duplicate key accepted")
    print("PASS six negative controls including a normalized transition change")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for k, expected, loss in [(3, (10,37,28), Q(1,5)), (4, (35,111,67), Q(3,35)),
                               (5, (126,281,206), Q(2,63))]:
        text = json.dumps(build(k), sort_keys=True, separators=(",", ":"))
        doc = decode(text)
        if k == 3:
            mutate(doc)
        result = validate(doc)
        assert result == (expected, (0,0,loss), loss, expected[0]*k**3), result
        print("PASS challenge K", k, "bytes", len(text), "layers", expected,
              "deficit", loss, "terminal inputs", result[-1], flush=True)

