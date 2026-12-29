"""Exact binary-cycle audit. Standard library only, no imports from the search or prior replays."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from json import loads
from math import comb, lcm
from pathlib import Path
import platform
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

SOURCE = Path(__file__).resolve().parents[1] / 'upper'
PAIR = ('AA', 'AB', 'BB')
H = sum(Q(1, k) for k in range(3, 11))


def strings(k, alphabet='AB'):
    return map(''.join, product(alphabet, repeat=k))


def invert(w):
    return ''.join('B' if x == 'A' else 'A' for x in w)


def completions(h):
    return map(''.join, product(*('AB' if x == '*' else x for x in h)))


def pair_counts(w):
    # Direct position-pair enumeration. The mixed position orders are identified.
    return Counter(''.join(sorted(pair)) for pair in combinations(w, 2))


def replay(doc, start):
    """Propagate transcript reach by the skip decisions only, broadcast to true words."""
    assert doc['c'] == [start.count(a) for a in 'AB'] and doc['d'] == 8
    raw = doc['entries']
    unit = lcm(*(Q(v).denominator for _, _, v in raw), *(comb(i, 2) for i in range(2, 11)))
    supplied = Counter()
    partial = Counter()
    for h, g, v in raw:
        assert 1 <= len(h) <= 8 and '*' in h and set(h) <= set('AB*')
        assert g in PAIR and (h, g) not in supplied
        z = Q(v)*unit
        assert z.denominator == 1 and z > 0
        supplied[h, g] = int(z)
        partial[h] += int(z)
    reach = {'': unit}
    delta = {}
    for j in range(9):
        assert len(reach) == 3**j
        demands = {}
        for w in strings(j):
            hist = pair_counts(start + w)
            den = comb(j + 2, 2)
            for g in PAIR:
                demands[w, g] = hist[g]*(unit//den)
            if j < 8:
                # The two kinds of pair need 2/(j+3) and 1/(j+3).
                delta[w] = Q(den + hist['AA'] + hist['BB'], den*(j+3))
        nxt = {}
        actual = Counter()
        for h, mass in reach.items():
            assert mass >= 0
            if '*' in h:
                assert mass == partial[h]
            if j < 8:
                skip = partial[h+'*']
                read = mass - skip
                assert 0 <= read <= mass
                nxt[h+'*'] = skip
                nxt[h+'A'] = nxt[h+'B'] = read
            for w in completions(h):
                if '*' in h and mass:
                    for g in PAIR:
                        demands[w, g] -= supplied[h, g]
                if j < 8:
                    actual[w] += read
        for w in strings(j):
            # At a full history the previous decision recursion has already fixed its mass.
            residual = [demands[w, g] for g in PAIR]
            assert min(residual) >= 0 and sum(residual) == reach[w]
            if j < 8:
                assert 0 <= actual[w] <= unit
                delta[w] -= Q(actual[w], unit)
        reach = nxt
    return delta


def tables(source=SOURCE):
    values = {}
    for start, tail in (('AA', '20'), ('AB', '11')):
        p = source/('opt-'+tail+'.json')
        buf = p.read_bytes()
        doc = loads(buf)
        d = replay(doc, start)
        print(p.name, sha256(buf).hexdigest(), len(doc['entries']), 'entries')
        print('  levels 0..8: 9841 histories, 511 true words, 255 read probabilities')
        # A reallocation conserving every history's total can still fail on the output law.
        old = doc['entries'][0][1]
        doc['entries'][0][1] = 'BB'
        assert old != 'BB'
        try:
            replay(doc, start)
        except AssertionError:
            print('  rejected mass-preserving output substitution')
        else:
            raise RuntimeError('invalid policy accepted')
        values[start] = d
    aa, ab = values['AA'], values['AB']
    return {
        'AA': aa,
        'BB': {w: aa[invert(w)] for w in aa},
        'AB': {w: (ab[w]+ab[invert(w)])/2 for w in ab},
    }


def cycle_values(ds):
    F, T, U = {}, {}, {}
    for w in strings(7):
        x, z, y = [sum(ds[g][w[:k]] for k in range(8)) for g in PAIR]
        F[w] = (x+y+2*z)/4
        T[w] = (x-y)/2
        U[w] = (x+y-2*z)/4
        assert (F[w]+T[w]+U[w], F[w]-U[w], F[w]-T[w]+U[w]) == (x,z,y)
    return F, T, U


def shifts(f):
    # Average the later coordinates explicitly. k and r are one-based.
    raw = Q(0)
    fair = Q(0)
    for k in range(1, 8):
        diffs = [[f[p+'A'+z] - f[p+'B'+z] for z in strings(7-k)] for p in strings(k-1)]
        dm = max(abs(t) for row in diffs for t in row)
        dc = max(abs(sum(row)/len(row)) for row in diffs)
        assert 0 <= dc <= dm
        raw += Q(2*k+5, 2)*dm
        fair += Q(2*k+5, 2)*dc
    return raw, fair


def constants(ds):
    f,t,u = cycle_values(ds)
    G = sum(f.values())/128
    assert sum(t.values()) == 0
    af,lf = shifts(f)
    at,lt = shifts(t)
    st = max(map(abs,t.values()))
    su = max(map(abs,u.values()))
    # R4 and R5 below denote the contributions of the reset signs and pair products.
    a, s = Q(13, 7), Q(5)
    R4 = (2*s/10 + 7*a)/8
    R5 = (4*(R4+s/10) + 7*12*a)/88
    assert R4 == Q(7,4) and R5 == Q(15,8)
    raw = af + at/10 + 2*(R4*st + R5*su)
    discrete = lf + lt/10 + R4*st + R5*su
    upper = Q(1,2)-G/H
    for name,val in [('H',H),('G',G),('A(F)',af),('A(T)',at),('L(F)',lf),('L(T)',lt),
                     ('norm(T)',st),('norm(U)',su),('original C',raw),('discrete C',discrete),
                     ('H/2 - discrete C',H/2-discrete),('1/2 - discrete C/H',Q(1,2)-discrete/H),
                     ('upper',upper)]:
        print(name, val, format(float(val),'.15g'))
    assert G == Q(1300448253921737,224210188238198400)
    assert raw == Q(154402230842825610162262660679325572574163,151856448116553989706311039178441447451200) < H
    assert discrete < Q(593,1000) < H/2
    assert upper == Q(158894172350394223,320389241208631920) < Q(495942,1000000)
    return discrete


if __name__ == '__main__':
    print(platform.system(), platform.machine(), platform.python_version())
    constants(tables(Path(sys.argv[1]) if len(sys.argv)>1 else SOURCE))
    print('PASS')
