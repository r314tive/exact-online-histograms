"""Finite exact checks for sections 4--6."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
import platform
import sys

if not __debug__:
    raise RuntimeError("Run without -O so that checks are active")


@lru_cache(maxsize=256)
def compositions(n, m):
    if m == 1:
        return ((n,),)
    return tuple((a,) + b for a in range(n + 1) for b in compositions(n - a, m - 1))


def box(c):
    return product(*(range(v + 1) for v in c))


def choose(c, g):
    return prod(comb(a, b) for a, b in zip(c, g))


def plus(c, a, r):
    return tuple(x + r * (i == a) for i, x in enumerate(c))


@lru_cache(maxsize=4096)
def price(c, K):
    # Return the minimum price directly from the full endpoint laws P.
    i, m = sum(c) + 1, len(c)
    k = min(i, K)
    cc = tuple(plus(c, a, 1) for a in range(m))
    common = sum(min(choose(z, g) for z in cc) for g in compositions(k, m))
    return 1 - F(common, comb(i, k))


def thinning():
    attempts = positive = 0
    worst = (F(-1), ())
    for K, m in product(range(2, 6), range(2, 5)):
        A = m*m*K*K
        for N in range(9):
            t = N + 1
            for c in compositions(N, m):
                full = price(c, K)
                avg = [F(0)] * t
                for z in box(c):
                    avg[sum(z)] += choose(c, z) * price(z, K)
                for q in map(F, ('1/8', '1/3', '1/2', '4/5', '1')):
                    p, d = q.numerator, q.denominator
                    gap = sum(x*p**(l+1)*(d-p)**(N-l)
                              for l, x in enumerate(avg)) / d**t - full
                    attempts += 1
                    if gap > 0:
                        positive += 1
                        assert gap**2 * t**3 * q <= (K*A)**2
                        worst = max(worst, (gap, (K, c, q)))
    print('thinning inequalities', attempts, 'strictly positive gaps', positive,
          'largest gap (K, old counts, q)', *worst)


def block_prices():
    attempts = positive = 0
    worst = (F(-1), ())
    valid_worst = worst
    for K, m in product(range(2, 5), (2, 3)):
        B = K*m*(2*(K-1)+comb(K-1, 2))
        old = compositions(K, m) + compositions(K+2, m) + ((K+1,)*m,)
        for z, b in product(old, (1, 2, 4)):
            j = sum(z) + 1
            assert sum(F(K, b*j+i+1) for i in range(b)) <= F(K, j)
            for d, a in product(compositions(b, m), range(m)):
                base = tuple(b*x+y for x, y in zip(z, d))
                gap = sum(price(plus(base, a, i), K) for i in range(b)) - price(z, K)
                attempts += 1
                assert gap*j*(j-1) <= B
                if gap > 0:
                    positive += 1
                    worst = max(worst, (gap, (K, z, b, d, a)))
                    if min(z) >= K+1:
                        valid_worst = max(valid_worst, (gap, (K, z, b, d, a)))
    print('block price inequalities', attempts, 'strictly positive gaps', positive,
          'largest gap (K, old counts, b, counts of u, next letter)', *worst)
    print('largest block gap under min(old counts) >= K+1', *valid_worst)


def forward_difference(n, b, g, r):
    # Newton coefficient of x -> comb(n + b*x, g), no distinguished-hit construction.
    return sum((-1)**(r-i)*comb(r, i)*comb(n+b*i, g) for i in range(r+1))


def correction():
    coeffs = hist = mixtures = 0
    for m, K in product((2, 3), range(2, 5)):
        gg = compositions(K, m)
        for C in (K+1, 5*K):
            a = (C-K)**K
            d = (C+1+K)**K
            assert (d-a)*C <= d*K*(2*K+1)
            for c, b in product(((C,)*m, tuple(C+2*i for i in range(m))), (1, 2, 3, 7)):
                s = sum(c)
                for u in compositions(b, m):
                    base = tuple(b*v+w for v, w in zip(c, u))
                    data = []
                    for g in gg:
                        terms = []
                        for r in box(g):
                            pc = choose(c, tuple(v-w for v, w in zip(g, r)))
                            wc = prod(forward_difference(x, b, y, z) for x, y, z in zip(base, g, r))
                            assert wc >= 0
                            terms.append((r, sum(r), pc, wc))
                        data.append(terms)
                    for ell in range(K+3):
                        k = min(ell, K)
                        PD, WD = comb(s+ell, K), comb(b*(s+ell+1), K)
                        assert WD >= b**K*PD
                        fact = factorial(k)
                        D = fact * PD * WD
                        coeff = []
                        for terms in data:
                            entries = []
                            for r, R, pc, wc in terms:
                                dc = d*WD*pc-a*PD*wc
                                assert dc >= 0
                                coeffs += 1
                                if R <= k:
                                    # k! clears every binom(k,R) denominator.
                                    entries.append((r, dc * comb(ell,R) * (fact//comb(k,R))))
                            coeff.append(entries)
                        hh = compositions(k, m)
                        residual = []
                        for H in hh:
                            row = [sum(w*choose(H,r) for r,w in entries) for entries in coeff]
                            assert min(row) >= 0 and sum(row) == (d-a)*D
                            residual.append(row)
                            hist += 1
                        for x in compositions(ell, m):
                            target = tuple(v+w for v,w in zip(c,x))
                            inflated = tuple(v+b*w for v,w in zip(base,x))
                            weights = tuple(choose(x,H) for H in hh)
                            for i,g in enumerate(gg):
                                expected = sum(z*row[i] for z,row in zip(weights,residual))
                                exact = fact * comb(ell,k) * (d*WD*choose(target,g)-a*PD*choose(inflated,g))
                                assert exact == expected
                            mixtures += 1
    print('nonnegative residual coefficients', coeffs, 'normalized conditional histograms',
          hist, 'exact full laws recovered by mixing', mixtures)


def short_words():
    # The upper mixture, and the lower switching mechanism at small illustrative
    # parameters h=2, pilot success=both types. The latter is a test of the
    # conditioning identity only. switch() tests the paper's actual h and C.
    def law(n, ones, K):
        k = min(K,n)
        return tuple(F(comb(ones,j)*comb(n-ones,k-j),comb(n,k)) for j in range(k+1))

    def mix(word, K, i, q):
        N = len(word)
        full = law(N, sum(word), K)
        out = [0]*len(full)
        incorrect = [0]*len(full)
        p,d = q.numerator,q.denominator
        for marks in product((0,1), repeat=N):
            count = sum(marks)
            weight = p**count*(d-p)**(N-count)
            marked = sum(y*r for y,r in zip(word,marks))
            chosen = law(count,marked,K) if count >= K else full
            for j,z in enumerate(chosen):
                out[j] += weight*z
                incorrect[j] += weight*(full[j] if sum(marks[:i]) < K else z)
        assert tuple(out) == tuple(d**N*z for z in full)
        return tuple(z/d**N for z in incorrect)

    upper = lower = wrong = 0
    for N in range(1,8):
        for word in product((0,1), repeat=N):
            for K in (2,3):
                mix(word,K,N,F(1,2))
                upper += 1
            if N < 3:
                continue
            full = law(N,sum(word),2)
            waiting = 1
            incorrect = [0,0,0]
            for i in range(3,N+1):
                y = sum(word[:i])
                conditional = F(2*y*(i-y),i*i) * F(1,8*i)
                discard = mix(word,2,i,F(2,i))
                for j,v in enumerate(discard):
                    incorrect[j] += waiting*conditional*v
                waiting *= 1-conditional
            lower += 1
            if any(z + waiting*v != v for z,v in zip(incorrect,full)):
                wrong += 1
    print('all short binary words, upper mixtures', upper,
          'illustrative pilot switches', lower, 'biased under permanent discard', wrong)


def switch():
    # A real admissible parameter point. Condition only on selection at i.
    m = K = n = 2
    C, h, i, M = 10, 160, 240, 241
    assert 2**((n-1)**4-1) < M <= 2**(n**4-1)
    assert h == 8*C*n and F(h,i) == F(2,3) and i+1 == M
    # Fixed word 0^120 1^121. Weight for reporting two ones.
    full = F(comb(121,2), comb(M,2))
    good = discard = success = success_mass = short_catchup = 0
    for x,y,z in product(range(121), range(121), (0,1)):
        j = x+y+z
        weight = comb(120,x)*comb(120,y)*2**j
        law = F(comb(y+z,2),comb(j,2)) if j >= K else full
        good += weight*law
        discard += weight*(law if x+y >= K else full)
        if min(x,y) >= C:
            success_mass += weight
            success += weight*law
        if x+y < K <= j:
            short_catchup += weight
    assert good == 3**M*full
    assert short_catchup == 960
    assert good-discard == 960*F(60,241)
    assert success < success_mass*full
    print('switch, P(two ones) at selection index 240 and stop 241', full,
          'permanent-discard shortfall 960*60/(241*3^241), successful-only law below target')
    # Check three binomial tails using the rational minorant (1-x/512)^512 <= exp(-x).
    for trials, p, a, b, exponent in (
            (h,F(1,2),0,4*C,F(C)), (h,F(1,8),4*C,h+1,F(2*C,3)),
            (30,F(2,3),0,C,F(C,4))):
        prob = sum(comb(trials,r)*p**r*(1-p)**(trials-r) for r in range(a,b))
        assert prob < (1-exponent/512)**512
    print('pilot and working count exact binomial tails', 3)


def precision():
    tested = 0
    for m, K, n in product((2,3,7,30,10**5), (2,4,17,100,10**6),
                           (2,3,4,7,15,100,4096,2**32)):
        c = K+1+(2*m-1).bit_length()
        A = m*m*K*K
        B = K*m*(2*(K-1)+comb(K-1,2))
        h, L, C = 8*c*n*n, n**3, c*n
        U = 1+K*K+K+2*K*A
        T = n**4  # upper bound on 1 + log(M)
        log_lower = F(2,3)*(T-1)  # log(2) >= 2/3 by the tangent to 1/x at 3/2
        eps_upper = F(9*T,2*C*C*L)+F(4*m,C)
        # 1/sqrt(h) <= 1, 1 + log h <= h, K/M <= K.
        E_upper = (K+B+F(K*K*(2*K+1)*T,C)+F(2*h*T,L)+2*K*A+K*h+
                   F(K*(K-1)*T,n)+2*K*L+2*K*T*eps_upper)
        Q = (K+B+F(K*K*(2*K+1),c)+16*c+2*K*A+8*K*c+K*(K-1)+
             2*K+2*K*(F(4*m,c)+F(9,2*c*c)))
        assert log_lower*2 >= T and E_upper <= Q*n**3
        assert (E_upper+U)/log_lower <= 2*(Q+U)/n
        tested += 1
    print('integer precision bounds under rational majorants', tested)


if __name__ == '__main__':
    print('Python', sys.version.split()[0], 'native', platform.system(), platform.release(), platform.machine())
    thinning()
    block_prices()
    correction()
    short_words()
    switch()
    precision()
    print('PASS finite identities and precision checks')
