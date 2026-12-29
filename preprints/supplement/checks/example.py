"""Verify the reader's example against the actual 30 deterministic policies."""
from contextlib import redirect_stdout
from collections import Counter
from fractions import Fraction as Q
import io
from itertools import combinations, product
import json
from pathlib import Path
import runpy


def make_data(binary_source):
    with redirect_stdout(io.StringIO()):
        play = runpy.run_path(str(binary_source))["play"]
    data = {}
    seen = {}
    for letters in product("AB", repeat=5):
        word = "".join(letters)
        paths = []
        for j in range(30):
            answers, visits = play(word, j)
            mask = "".join(x if i in visits else "." for i,x in enumerate(word,1))
            for t in range(5):
                key = (j,mask[:t])
                assert seen.setdefault(key, t+1 in visits) == (t+1 in visits)
                assert seen.setdefault((j,mask[:t+1],"answer"), answers[t]) == answers[t]
            paths.append([mask, *answers])
        prices, laws = [], []
        for n in range(1,6):
            def law(w):
                return Counter("".join(sorted(x)) for x in combinations(w, min(n,2)))
            x, y = [law(word[:n-1]+c) for c in "AB"]
            m = x.total()
            assert 30 % m == 0
            baseline = 30-30*(x & y).total()//m
            used = sum(row[0][n-1] != "." for row in paths)
            ordinary = min(30,60//n)
            assert used-baseline == (2 if n == 5 and word[:4].count("A") == 2 else 0)
            prices.append([baseline,used,ordinary])
            ref = law(word[:n])
            hist = Counter(row[n] for row in paths)
            assert hist == Counter({a:b*(30//m) for a,b in ref.items()})
            laws.append([hist[z] for z in ("AA","AB","BB")])
        data[word] = dict(prices=prices, pairs=laws[1:], paths=paths)
    hard = data["AABBB"]
    assert [Q(sum(a),30) for a in zip(*hard["prices"])] == [Q(16,5),Q(49,15),Q(107,30)]
    assert hard["pairs"][-1] == [3,18,9]
    assert Q(9,10)-Q(2,3)-Q(1,6) == Q(1,15)
    return data


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    root = Path(__file__).resolve().parents[1]
    expected = make_data(root/"part1/checks/five.py")
    demo = (root/"five-letters.html").read_text(encoding="utf-8")
    stored = demo.split('<script id="witness" type="application/json">')[1].split('</script>')[0]
    assert json.loads(stored) == expected
    assert len(expected) == 32
    print("PASS reader example 32 words, 30 tapes, 4800 decisions, 160 exact stop laws")

