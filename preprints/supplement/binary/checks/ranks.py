"""Small exact checks for the stationary phase, rank arithmetic and cycle accounting."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

audit = runpy.run_path(str(Path(__file__).with_name('check.py')))
H = audit['H']
PAIR = audit['PAIR']
alpha = tuple(1/(H*(j+3)) for j in range(8))


def hist(w):
    a = w.count('A')
    b = w.count('B')
    mass = [comb(a, 2), a*b, comb(b, 2)]
    return tuple(Q(v, comb(a+b, 2)) for v in mass)


def stat(p):
    return p[0]-p[2], p[0]-p[1]+p[2]


def rank(r, d, N, m):
    if not r <= m <= N-d+r:
        return Q(0)
    return Q(comb(m-1,r-1)*comb(N-m,d-r),comb(N,d))


def rank_identities():
    # Integrate each beta polynomial by expanding its integer powers.
    for d, j, power in ((10,3,0),) + tuple((9,j,1) for j in range(1,10)):
        for m in range(1, 81):
            v = Q(0) if m<j else comb(m-1,j-1)*sum(
                Q((-1)**i * comb(j-1+power,i),m-j+1+i) for i in range(j+power))
            target = Q(j,m*(m+1)) if power else Q(1,m)
            assert v == (target if m>=j else 0)
    for N in range(10, 81):
        den = comb(N, 10)
        assert tuple(alpha[j]*(1-Q(j+3,N+1)) + alpha[j-1]*Q((j-1)%8+3,N+1) for j in range(8)) == alpha
        assert sum(rank(3,10,N,m) for m in range(1,N+1)) == 1
        for m in range(1,N):
            p = rank(3,10,N,m)
            a,b = rank(2,9,N-1,m), rank(3,9,N-1,m)
            assert p - rank(3,10,N,m+1) == Q(10,N)*(b-a)
            assert p/(N-m) == Q(10,7*N)*b
            if m < 11:
                continue
            # Evolve from a reset, killing on completion. No later reset included.
            state = [Q(1)] + [Q(0)]*7
            for i in range(m+1,N+1):
                state = [state[j]*(1-Q(j+3,i)) + (state[j-1]*Q(j+2,i) if j else 0) for j in range(8)]
            assert 10*state[7]/m == p
    print('Stationarity, reset transition, first differences, 9- and 10-rank identities through N=80: PASS')


def play(word, ds, F, T, U):
    @lru_cache(maxsize=None)
    def prefix(g,w):
        return sum((ds[g][w[:j]] for j in range(len(w))), Q(0))
    reset = {}
    warm, live = alpha, {}
    value = Q(0)
    charged = Q(0)
    for N in range(10, len(word)):
        n, x = N+1, word[N]
        before = hist(word[:N])
        after = hist(word[:n])
        phase = list(warm)
        virtual = [sum(warm)*p for p in before]
        baseline = sum(warm)*(2-before[1])/n
        end = Q(0)
        new = Counter()
        newwarm = [Q(0)]*8
        restart = [Q(0)]*3
        first = warm[7]*Q(10,n)
        for j, mass in enumerate(warm):
            moved = mass*Q(j+3,n)
            newwarm[j] += mass-moved
            if j<7:
                newwarm[j+1] += moved
            else:
                for i in range(3):
                    restart[i] += moved*after[i]
        for (g,w), mass in live.items():
            j = len(w)
            phase[j] += mass
            old = hist(g+w)
            for i in range(3):
                virtual[i] += mass*old[i]
            marked = mass*Q(j+3,n)
            new[g,w] += mass-marked
            baseline += marked*(2-old[1])/(j+3)
            value += marked*ds[g][w]
            if j<7:
                new[g,w+x] += marked
            else:
                end += marked*(prefix(g,w)+ds[g][w])
                for i,p in enumerate(hist(g+w+x)):
                    restart[i] += marked*p
        assert tuple(phase) == alpha and tuple(virtual) == before
        assert baseline == (2-before[1])/n
        assert sum(restart) == 1/(H*n)
        for i,g in enumerate(PAIR):
            new[g,''] += restart[i]
        reset[n] = stat([p*H*n for p in restart])
        live,warm = new,newwarm
        assert sum(live.values())+sum(warm) == 1
        assert value == charged+end+sum(mass*prefix(g,w) for (g,w),mass in live.items())
        charged += end

        # Independently average all seven-subsets and use the exact finite-population moment.
        first_cond = first*H*n
        t,s = stat(after)
        t *= first_cond
        s *= first_cond
        predicted = Q(0)
        left = first_cond
        for m in range(11,n-7):
            p = rank(3,10,N,m)
            left += p
            u,v = reset[m]
            gap = word[m:N]
            l = len(gap)
            B = gap.count('A')-gap.count('B')
            mu = Q(B,l)
            pair = Q(B*B-l,l*(l-1))
            sign = 1 if x=='A' else -1
            t += p*(2*u+7*mu+sign)/10
            s += p*(2*v+4*u*(sign+7*mu)+14*sign*mu+42*pair)/90
            batch = Counter(map(''.join,combinations(gap,7)))
            predicted += p*sum(c*(F[w]+u*T[w]+v*U[w]) for w,c in batch.items())/comb(l,7)
        assert left == 1
        assert (t,s) == reset[n]
        assert predicted/(H*n) == end
    # Fixed stop at the very last position.
    terminal = [sum(warm)*p for p in hist(word)]
    for (g,w),mass in live.items():
        for i,p in enumerate(hist(g+w)):
            terminal[i] += p*mass
    assert tuple(terminal) == hist(word)
    print('Fixed stops 10..%d, reset moments and complete charges for %s: PASS' % (len(word),word))


if __name__ == '__main__':
    rank_identities()
    ds = audit['tables'](Path(sys.argv[1]) if len(sys.argv)>1 else audit['SOURCE'])
    values = audit['cycle_values'](ds)
    for word in ('A'*29,'AB'*14,'A'*10+'B'*18,'AABBAAAABABBBBABABBABBBAAAAAA','AAAABBBBABBAABBABBAABABABBAB'):
        play(word, ds, *values)
    print('PASS')
