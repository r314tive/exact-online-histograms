"""Recheck the lower certificate without importing the authors' verification code.

The state uses four nested sets of active switch starts, stored by cardinality.
All inequalities use integers.  Logs use a positive atanh series.
"""
import json
import sys
from array import array
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import accumulate
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required")
BASE = Path(__file__).resolve().parents[1]
raw = (BASE / "lower" / "a1.json").read_bytes()
print(sys.version, sha256(raw).hexdigest())
d = json.loads(raw)
M, J, L, K = d['M'], d['J'], d['L'], d['K']
assert (M, J, L, K) == (92, list(range(0, 92, 2)), 16, 5)
end = lambda j: min(M, j+L)
starts = [tuple(j for j in J if j <= t < end(j)) for t in range(M)] + [()]
assert max(map(len, starts)) == 8
f = [0]*M
beta = [0]*M
gamma = {(j, t): 0 for t in range(M) for j in starts[t]}
c = gamma.copy()
b = gamma.copy()
occ = {j: [] for j in J}
total = 0
assert len(d['weights']) == 1954
for tag, *arg, w in d['weights']:
    assert all(type(index) == int for index in arg+[w]) and w > 0
    total += w
    t = arg[-1]
    assert t in range(M)
    if tag in ('evt', 'cost'):
        assert arg == [t]
        if tag == 'evt':
            beta[t] += w
        else:
            for h in range(t+1):
                f[h] += w
    else:
        j = arg[0]
        assert j in starts[t]
        if tag == 'occ':
            assert len(arg) == 3 and j <= arg[1] <= t
            occ[j].append((arg[1],t,w))
        elif tag == 'evtH':
            assert arg == [j,t]
            gamma[j,t] += w
        else:
            assert tag == 'costH' and arg == [j,t]
            b[j,t] += w
            for h in range(j):
                f[h] += w
            for h in range(j,t+1):
                c[j,h] += w
assert total == 521427668777245

def price(j,p,t):
    return sum(w for u,v,w in occ[j] if p < u <= t <= v)-c[j,t]

tail = {}
tails = 0
for j in J:
    for p in range(end(j)-1,j-1,-1):
        opts = [price(j,p,t) + gamma[j,t] + tail[j,t] for t in range(p+1,end(j))]
        tail[j,p] = max([0]+opts)
        assert price(j,p,p) + gamma[j,p] <= 0
        tails += 1 + len(opts)

# x[q] is the number of oldest active windows whose counter is at least q.
# q=1 is implicit. On a match shift these prefix sizes by one level.
# On a mismatch every previously nonempty window reaches all four levels.
@cache
def options(m):
    return [(u,v,w,x) for u in range(m,-1,-1) for v in range(u,-1,-1)
            for w in range(v,-1,-1) for x in range(w,-1,-1)]

ix = {k:i for i,k in enumerate(options(8))}
V = [array('q',[0])*len(ix) for _ in range(M)]
states = decisions = loops = 0
for p in range(M-1,-2,-1):
    ell = len(starts[p])
    area = options(ell)
    states += len(area)
    best = [0]*len(area)
    # Process later cells first. The same-cell acyclic updates are last.
    for t in range(M-1,max(0,p)-1,-1):
        jj = starts[t]
        m = len(jj)
        kept = len(set(starts[p]).intersection(jj))
        dropped = ell - kept
        cut = [max(0,k-dropped) for k in range(ell+1)]
        P = list(accumulate((price(j,p,t) for j in jj), initial=0))
        R = list(accumulate((gamma[j,t] for j in jj), initial=0))
        A = list(accumulate((tail[j,t] for j in jj), initial=0))
        flip = ix[(kept,)*4]
        base = 2*(beta[t] - f[t] + P[m]-P[kept])
        for i,k in enumerate(area):
            u,v,w,x = (cut[l] for l in k)
            match = ix[kept,u,v,w]
            # Group consecutive starts by the same rank k=1 through 4.
            z = (base + 2*(P[kept]-P[u]) + 4*(P[u]-P[v]) +
                 8*(P[v]-P[w]) + 16*(P[w]-P[x]+A[w]-A[x]))
            de = (-beta[t] + 2*(R[kept]-R[u]) + 4*(R[u]-R[v]) +
                  8*(R[v]-R[w]) + 16*(R[w]-R[x]))
            decisions += 2
            score = z + max(0,de)
            if t == p and k == (ell,)*4:
                assert match == flip == ix[k] and score <= 0
                loops += 2
            else:
                assert t > p or max(match,flip) < ix[k]
                rhs = score + V[t][flip] + V[t][match]
                best[i] = max(best[i],(rhs+1)//2)
            if t == p:
                V[t][ix[k]] = best[i]
print("state count / tested moves / tails / self loops / debit", states, decisions, tails, loops, best)
assert (states,decisions,tails,best)==(40193,3309248,5612,[431529])

# Independently enclose each log at precision B by 2 atanh((x-1)/(x+1)).
B = 10**64
def logB(x):
    assert 1 <= x <= 2
    num, den = (x-1).numerator, (x-1).denominator
    den = 2*den + num
    assert 3*num <= den
    u = B*num//den
    v = -(-B*num//den)
    lo = hi = 0
    for k in range(1,151,2):
        lo += 2*u//k
        hi += -(-2*v//k)
        u = u*num**2//den**2
        v = -(-v*num**2//den**2)
    assert 2*B*9 < 151*(3**151)*8
    return lo,hi+1

assert d['unit']==10**8 and len(d['inverse_ratios'])==M
inv = [Q(1)]
for value in d['inverse_ratios']:
    assert type(value) is int and 5*10**7 <= value < 10**8
    inv.append(inv[-1]*value/d['unit'])
assert 68602530 < 1/inv[-1] < 68602531
Glo = Ghi = -best[0]*B
Tlo = Thi = 0
for t in range(M):
    lo,hi = logB(inv[t]/inv[t+1])
    charge = f[t] + sum(c[j,t] for j in starts[t])
    Tlo += lo*charge
    Thi += hi*charge
    coeff = beta[t]-f[t]
    for j in starts[t]:
        coeff += 2*(gamma[j,t]-c[j,t])
        corr = B*(c[j,t]-2*gamma[j,t])*(inv[t]-inv[t+1])/inv[j]
        Glo += corr
        Ghi += corr
        if b[j,t]:
            a0,a1 = logB(2-inv[t+1]/inv[j])
            Tlo += b[j,t]*a0
            Thi += b[j,t]*a1
    Glo += min(lo*coeff,hi*coeff)
    Ghi += max(lo*coeff,hi*coeff)
for j in J:
    for u,v,w in occ[j]:
        a = inv[v+1]/inv[u]
        delta = w*B*(1-a)*(1+a-inv[v+1]/inv[j])
        Glo += delta
        Ghi += delta
Glo,Ghi,Tlo,Thi = [Q(q,B) for q in (Glo,Ghi,Tlo,Thi)]
assert 0 < Glo <= Ghi and 0 < Tlo <= Thi
lo,hi = Glo/Thi,Ghi/Tlo
def outward(x,upper=False):
    scaled = x * 10**36
    a = -((-scaled)//1) if upper else scaled//1
    return ('-' if a<0 else '')+'%d.%036d'%divmod(abs(a),10**36)
print("G",outward(Glo),outward(Ghi,True))
print("T",outward(Tlo),outward(Thi,True))
print("ratio",outward(lo),outward(hi,True))
lmargin = Glo-Q('.1607242531844289')*Thi
umargin = Ghi-Q('.1607242531844290')*Tlo
print("margin lower",outward(lmargin),"next upper",outward(umargin,True))
assert lmargin > Q('.00239345') and umargin < Q('-.00720')
print("PASS")
