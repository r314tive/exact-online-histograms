"""Finite exact checks for the composition argument, independent of any LP.
Run with python3 -I -B checks/composition.py. Histograms quotient only by
position permutations. Rational probabilities use integers with common
denominators or Fraction. Square only nonnegative sides of root bounds.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, lcm, prod
import platform
import sys

stats = Counter()


@lru_cache(None)
def hist(m, n):
    if m == 1:
        return ((n,),)
    return tuple((a,) + b for a in range(n+1) for b in hist(m-1, n-a))


def add(c, x):
    return tuple(a+b for a, b in zip(c, x))


@lru_cache(None)
def ways(c, g):
    return prod(comb(n, k) for n, k in zip(c, g))


@lru_cache(None)
def price(c, K):
    # Compute d from full laws of possible extensions, including i <= K.
    m, i = len(c), sum(c)+1
    k = min(i, K)
    ext = [add(c, e) for e in hist(m, 1)]
    common = sum(min(ways(h, g) for h in ext) for g in hist(m, k))
    return 1 - Q(common, comb(i, k))


def inflate(c, d):
    return tuple(sum(d)*x+y for x, y in zip(c, d))


@lru_cache(None)
def difference(n, b, g, r):
    # Newton coefficient by inclusion-exclusion, without using the bound.
    return sum((-1)**(r-i)*comb(r, i)*comb(n+b*i, g) for i in range(r+1))


@lru_cache(None)
def substitution(m, K, length):
    k = min(K, length)
    scale = lcm(*(comb(k, r) for r in range(k+1)))
    terms = {}
    for h in hist(m, k):
        terms[h] = [(r, ways(h, r)*comb(length, degree)*(scale//comb(k, degree)))
                    for degree in range(k+1) for r in hist(m, degree) if ways(h, r)]
    return scale, terms


def reverse(c, d, K):
    m, b, C = len(c), sum(d), min(c)
    theta = Q(C-K, C+1+K)**K
    p, q = theta.numerator, theta.denominator
    old = inflate(c, d)
    outputs = hist(m, K)
    coeff = {}
    for g in outputs:
        for r in product(*(range(v+1) for v in g)):
            target = ways(c, tuple(v-y for v, y in zip(g, r)))
            sim = prod(difference(n, b, v, y) for n, v, y in zip(old, g, r))
            assert 0 <= p*sim <= q*b**K*target, (c, d, g, r)
            coeff[g, r] = (target, sim)
            stats['coefficient_pairs'] += 1
    for length in range(K+3):
        j = sum(c)+length
        a, z = comb(j, K), comb(b*(j+1), K)
        assert z >= b**K*a
        scale, terms = substitution(m, K, length)
        unit = (q-p)*a*z*scale
        residual = {}
        for h, sub in terms.items():
            for g in outputs:
                num = 0
                for r, mult in sub:
                    if (g, r) in coeff:
                        t, s = coeff[g, r]
                        num += (q*z*t-p*a*s)*mult
                assert num >= 0, (c, d, length, g, h)
                residual[h, g] = num
            assert sum(residual[h, g] for g in outputs) == unit
            stats['residual_vectors'] += 1
        for x in hist(m, length):
            cx = add(c, x)
            full = inflate(cx, d)
            sample = [(h, ways(x, h)) for h in terms if ways(x, h)]
            weight = comb(length, min(K, length))
            assert sum(w for _, w in sample) == weight
            for g in outputs:
                observed = sum(w*residual[h, g] for h, w in sample)
                expected = (q*z*ways(cx, g)-p*a*ways(full, g))*weight*scale
                assert observed == expected, (c, d, x, g)
                stats['mixture_coordinates'] += 1
            stats['suffix_histograms'] += 1
            stats['empty_suffixes'] += (length == 0)
    # Check summed prices in a block, including earlier copies of its letter.
    B = K*m*(2*(K-1)+comb(K-1, 2))
    n = sum(c)
    for e in hist(m, 1):
        block = sum(price(tuple(x+i*y for x, y in zip(old, e)), K) for i in range(b))
        assert block <= price(c, K) + Q(B, n*(n+1))
        stats['block_bounds'] += 1


def forward(c, K):
    # All position subsets via their exact multiplicities. Condition on j
    # retained past positions. The read comparison concerns the next symbol.
    n, m = sum(c), len(c)
    t, A = n+1, m*m*K*K
    bins = [[] for _ in range(t)]
    for h in product(*(range(v+1) for v in c)):
        bins[sum(h)].append((h, ways(c, h)))
    r = price(c, K)
    averaged = []
    for j, layer in enumerate(bins):
        total = comb(n, j)
        assert sum(w for _, w in layer) == total
        avg = sum(w*price(h, K) for h, w in layer)/total
        averaged.append(avg)
        if t > K:
            d = avg*Q(j+1, K) if j+1 > K else Q(1)
            assert max(0, d-r*Q(t, K))**2*(j+2) <= A*A
            stats['conditional_price_bounds'] += 1
        if j >= K:
            for g in hist(m, K):
                # Stop at n. For j<K we use an independent original sample.
                numerator = sum(w*ways(h, g) for h, w in layer)
                assert numerator*comb(n, K) == ways(c, g)*total*comb(j, K)
                stats['conditional_law_coordinates'] += 1
    for q in (Q(1), Q(1, 2), Q(1, 3), Q(2, 3), Q(1, 8)):
        marked = Q(0)
        for j, avg in enumerate(averaged):
            mass = comb(n, j)*q**j*(1-q)**(n-j)
            assert q*mass/(j+1) == comb(t, j+1)*q**(j+1)*(1-q)**(n-j)/t
            marked += q*mass*avg
            stats['binomial_identities'] += 1
        assert max(0, marked-r)**2*t**3*q <= (K*A)**2, (c, K, q)
        stats['thinned_price_bounds'] += 1
    stats['past_histograms'] += 1
    stats['represented_past_words'] += prod(comb(sum(c[:i+1]), v) for i, v in enumerate(c))


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O')
    print(platform.system(), platform.release(), platform.machine(), platform.python_version())
    print('reverse: m=2..3 K=2..4 c_a=K+1..K+2 b=1..3 all d=counts(u), g, H, suffix lengths 0..K+2')
    print('forward: m=2..3 K=2..4 past lengths 0..9 all count vectors, subset sizes, q=1,1/2,1/3,2/3,1/8')
    for m, K in product((2, 3), range(2, 5)):
        for c in product(range(K+1, K+3), repeat=m):
            for b in range(1, 4):
                for d in hist(m, b):
                    reverse(c, d, K)
        for n in range(10):
            for c in hist(m, n):
                forward(c, K)
        price.cache_clear()
        ways.cache_clear()
    for name in sorted(stats):
        print(name, stats[name])
    print('PASS. Finite distribution and price identities only. No optimal policy or LP values computed.')
