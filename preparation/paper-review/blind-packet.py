"""Cross-check five-prefix reduction and the fixed-law reading of section 8.
Run nice -n 15 python3 -IBS paper-review/blind-packet.py from pointwise/.
"""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import and_
from pathlib import Path
import json
import runpy

if not __debug__:
    raise SystemExit("Assertions required")
here = Path(__file__).resolve().parent
p = runpy.run_path(str(here / "packet.py"))
I, u, U, E, S, h, inc = (p[k] for k in ("I", "u", "U", "E", "S", "h", "inc"))
law, plus, minus, times, audit = (p[k] for k in ("law", "plus", "minus", "times", "audit"))
J, j = range(1, 5), 0
z = inc(u, j)

# Cross-check all forced laws by counting the *full* stopped answer first.
for n in (5,6,7):
    for w in combinations_with_replacement(I,n):
        hist = tuple(w.count(i) for i in I)
        ans = [Counter(tuple(t.count(i) for i in I) for t in combinations(w+(c,),5))
               for c in I]
        common = reduce(and_,ans)
        for c in I:
            target = Counter({S(y):k for y,k in common.items()})
            for y,k in (ans[c]-common).items():
                assert y[c]
                target["r",inc(y,c,-1)] += k
            assert law(hist,c) == times(target,F(336,comb(n+1,5)))
print("PASS all 3330 forced laws from full stopped answers")

# Use only the length-six state laws, never their original latent decomposition.
records = json.loads((here.parent / "exact/data/machine179.json").read_bytes())["layers"][0]
prefixes = ["".join(w) for w in combinations_with_replacement("01234", 5)]
def mu(w):
    rec = records[prefixes.index(w[:5])]
    seen = Counter()
    for part in rec["next_skip"], rec["next_read"][int(w[5])]:
        for key, value in part.items():
            seen[int(key)] += 336*F(value)
    assert seen.total() == 336
    return +seen

def supp(histograms, observed):
    return set.intersection(*(set(law(x, c)) for x in histograms for c in observed))

main = mu("012340")
marked = Counter()
for i, a, d, w in [(1,44,46,"000234"), (2,33,35,"000134"),
                   (3,26,28,"000124"), (4,20,22,"000123")]:
    assert i != j and str(i) not in w
    other = mu(w)
    assert (main[a],main[d]) == (41,15) and other[a] and other[d]
    marked.update({a:41,d:15})
    both = (z, tuple(w.count(str(k)) for k in I))
    allowed = {S(h(i,j)), U(i)} | {E(i,k,j) for k in J if k != i}
    for b in I:
        assert supp(both,[b]) <= allowed
    assert not (supp(both,[i]) & supp([inc(u,k) for k in I],[i]))
    for c in I:
        assert supp([inc(x,b) for x in both for b in I],[c]) <= allowed
        assert supp([inc(x,j) for x in both],[c]) & set(map(U,I)) <= {U(i)}
assert marked <= main and marked.total() == 224
assert reduce(and_, (mu("01234"+str(a)) for a in I)) == {75:112}
print("PASS five-prefix marking:", marked.total(), "plus original nine rows")

# Every support union of mass >=224 in this fixed law has mass >=228.
weights = (57,57,57,57,108)
masses = {sum(part) for n in range(6) for part in combinations(weights,n)}
assert min(m for m in masses if m>=224) == 228

# Witness with fixed pi_i = 56 Y_i, mu_B = 57 sum Y_i + 108 C.
# On first read a=i send 1 additional unit to Y_i, 57 to each other Y, 108 to C.
# On a!=i the read goes to one fresh state of mass 280 depending on (i,j,a).
# Every table below is in reached units, not normalized probabilities.
M, Q, R = {}, {}, {}
for i in J:
    M[i] = [plus(p["middle"](i,j,b,F(1)), Counter({S(h(i,j)):1})) for b in I]
    Q[i] = [p["packet_skip"](i,j,c,F(0)) for c in I]
    for b in I:
        R[i,b] = []
        for c in I:
            transfer = (Counter({S(h(i,b)):1}) if b != i else
                        Counter({U(k): F(p["gamma"](k,b,c),4) for k in I if k != b}))
            R[i,b].append(plus(p["packet_read"](i,j,b,c,F(0),"B"), transfer))
CM = [minus(law(z,b), *(M[i][b] for i in J)) for b in I]
CQ = [p["Q0"](c) for c in I]
g7 = audit(z, [(M[i],57,16) for i in J] + [(CM,108,48)])
assert g7.total() == 4 and 1 + 3*57 + 108 == 280
for b in I:
    states = [(Q[i],16,None) for i in J] + [(R[i,b],41,None) for i in J] + [(CQ,48,None)]
    CR = [minus(law(inc(z,b),c), *(rows[c] for rows,_,_ in states)) for c in I]
    g8 = audit(inc(z,b), states + [(CR,60,None)])
    assert g8.total() == 4 + (F(16,3) if b == j else 0)

r = F(56,57)
scaled = lambda rows: [times(row,r) for row in rows]
checked = 0
for i in J:
    assert p["state"]([law(h(i,j),a) for a in I],336,56).total() == 280
    for a in I:
        if a == i:
            continue
        past = inc(h(i,j),a)
        need = 96-16*r
        Y = scaled(M[i])
        rest = [minus(law(past,b),Y[b]) for b in I]
        audit(past, [(Y,56,16*r),(rest,280,need)])
        terminal = [[minus(law(inc(past,b),c),times(Q[i][c],r),times(R[i,b][c],r))
                     for c in I] for b in I]
        common = reduce(and_, (row for line in terminal for row in line))
        assert common.total() >= need
        skip = times(common,need/common.total())
        for b in I:
            rest = [minus(row,skip) for row in terminal[b]]
            audit(inc(past,b),[(scaled(Q[i]),16*r,None),(scaled(R[i,b]),41*r,None),
                               ([skip]*5,need,None),(rest,280-need,None)])
            checked += 1
assert checked == 80
print("PASS fixed-law example: m=228, S=64, d7=4, d8-336L=4,",checked,"partial triples")

