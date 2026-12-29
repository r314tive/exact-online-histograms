"""D48 price and covering certificate. All path and cover computations use integers."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb as C
from pathlib import Path
if not __debug__:
    raise RuntimeError("run without -O")

d = 709
data = Path(__file__).with_name('prices-48.txt').read_bytes()
assert sha256(data).hexdigest() == 'ffabc7a69668db9971d4da828d996325ff1d9ea40ed652d1bf440cc3a4f9a0d0'
rows = {(t,f,H,b):w for t,f,H,b,w in (map(int,r.split()) for r in data.splitlines())}
assert len(rows) == len(data.splitlines()) == 909
upper = Q()
for (t,f,H,b),w in rows.items():
    B = 20 if t <= 30 else 30
    n = t-B-1
    assert 21 <= t <= 48 and f in (0,1) and 0 <= H < 2**n and w > 0
    assert 0 <= b <= min(5-f,n-H.bit_count())
    count = C(n-H.bit_count(),b)*(C(B,5-f-b)-1000*(B==30 and b==f==1))
    upper += Q(w*count,C(t,5))

margin = d*(1+sum(Q(t-5,t) for t in range(31,47)))-upper
assert margin / d == Q(3992849941451964517,3692811014303212882080)
m = {}
for t in range(21,49):
    n = t-(21 if t <= 30 else 31)
    for f in (0,1):
        block = [(H,b,w) for (a,e,H,b),w in rows.items() if (a,e)==(t,f)]
        m[t,f] = costs = []
        for S in range(2**n):
            q = [0]*(6-f)
            for H,b,w in block:
                if S & H == H:
                    q[b] += w
            costs.append(min(q[:1+n-S.bit_count()]))
        if f:
            assert max(costs)+d*(31<=t<=46) <= 5*d

P = [sum(m[21+i,1-((T>>i)&1)][T%(1<<i)] for i in range(10)) for T in range(1024)]
assert min(P) == 6*d
worst = 0
for Y in range(2**18):
    later = 0
    for i in range(17,-1,-1):
        f = 1-((Y>>i)&1)
        cost = m[31+i,f][Y%(1<<i)]
        if f and cost:
            assert later >= 0
            if i==17:
                assert Y & (3<<15) == 3<<15
        later += cost - d*(not f and i<16)
    worst = min(worst,later)
assert worst == -5*d
print('rows',len(rows),'C minimum',min(P),'Y minimum',worst,'margin / 709',margin/d)

# A marked skip of price zero stays free if an earlier skip is removed.
# We also need the implication from 47 to 46 when both are skipped.
for j in range(17):
    q = m[31+j,0]
    for S,cost in enumerate(q):
        assert cost == 0 or cost >= d
        if not cost:
            assert all(q[S^(1<<i)] == 0 for i in range(j) if S>>i&1)
for S in range(1<<15):
    assert not m[46,0][S] or m[47,0][S|(1<<15)] >= d

# Enumerate the sets of free y positions. Classes 0..4 avoid 47.
# Class 5 has seven y positions including 46 and 47.
counts = [0]*6
for Y in range(1<<17):
    if any((Y>>i)&1 and m[31+i,0][Y%(1<<i)] for i in range(17)):
        continue
    size = Y.bit_count()
    if Y < (1<<16) and 6 <= size <= 10:
        counts[10-size] += 1
    if Y>>15 == 3 and size == 7:
        counts[5] += 1
assert counts == [5436,9666,11928,11084,7917,2926]

# Weights in units of 1/180. The first four classes require no table.
weights = [{} for _ in counts]
for mask,cost in enumerate(P):
    k = mask.bit_count()
    if k <= 3:
        weights[k][mask] = 180*max(0,(11-k)*d-cost)
data = Path(__file__).with_name('cover-48.txt').read_bytes()
assert sha256(data).hexdigest() == '0c4dd1d5223a42b8ea75091ffa1b862fe1ef7b6686a7067436c532d0f176dbb2'
assert len(data.splitlines()) == 295
for line in data.splitlines():
    k,A,w = map(int,line.split())
    assert k in (3,4) and 0 <= A < 1024 and A.bit_count() == k and w > 0
    table = weights[8-k]
    assert A not in table
    table[A] = w

checks = 0
for T,cost in enumerate(P):
    h = [sum(w for A,w in col.items() if A&T == A) for col in weights]
    for r in range(17):
        required = 180*((1+r)*d-cost)
        regular = sum(h[k]*C(r,10-k) for k in range(4))
        assert regular + h[4]*C(r,6) >= required
        assert (h[5] if r == 6 else regular) >= required
        checks += 2
assert checks == 34816
totals = [Q(sum(col.values()),180) for col in weights]
assert totals == [709,7090,30827,73134,Q(184541,2),Q(259067,18)]
N = sum(n*t for n,t in zip(counts,totals))
lower = margin/(N + 5*d)
assert N == Q(36419869883,18)
assert lower == Q(3992849941451964517,10538468287235784968047095120)
assert lower > Q(37888,10**14)
print('free sets',counts,'totals',*totals)
print('cover checks',checks,'weight',N,'lower',lower,float(lower))
# Dropping the extra class leaves some debts uncovered at r = 6.
assert any(7*d > cost for cost in P)
print('PASS positive excess at 48')
