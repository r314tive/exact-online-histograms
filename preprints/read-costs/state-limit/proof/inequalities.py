"""Finite checks for the two-layer lower bound."""
import itertools as it
import math
from collections import Counter
from fractions import Fraction as R



def hist(k, n):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for v in hist(k - 1, n - i):
                yield (i,) + v


def add(z, *letters):
    v = list(z)
    for i in letters:
        v[i] += 1
    return tuple(v)


def sub(z, *letters):
    v = list(z)
    for i in letters:
        v[i] -= 1
    assert min(v) >= 0
    return tuple(v)


def contained(x, y):
    return all(a <= b for a, b in zip(x, y))


def enumerate_law(z):
    """Integer masses by omitting positions, keeping repeated letters labeled."""
    k = len(z)
    positions = [i for i in range(k) for _ in range(z[i])]
    result = Counter(sub(z, *omit) for omit in it.combinations(positions, len(positions) - k))
    assert sum(result.values()) == math.comb(sum(z), k)
    return result


def shared(laws, z):
    it_laws = iter(laws[add(z, b)] for b in range(len(z)))
    shared_mass = next(it_laws).copy()
    for c in it_laws:
        shared_mass &= c
    return shared_mass


def test_k(k):
    letters = range(k)
    u = (1,) * k
    h = {(i, j): add(sub(u, i), j) for i in letters for j in letters if i != j}
    holes = {v: i for (i, j), v in h.items()}
    HH = set(h.values())
    basis = set(hist(k, k)) - HH - {u}
    assert len(basis) + k * (k - 1) + 1 == math.comb(2*k - 1, k)
    D = [math.comb(k + s, k) for s in range(4)]
    laws = [{z: enumerate_law(z) for z in hist(k, k+s)} for s in range(4)]
    skip = [{z: shared(laws[s+1], z) for z in laws[s]} for s in range(3)]

    # Classical skip on non-u and one extra self-replacement on u.
    deficits = []
    for s in range(3):
        for z, current in laws[s].items():
            opt = skip[s][z]
            assert set(opt) == set(current)
            for y, count in current.items():
                supplied = R(count * (s + 1 + (y == u)) * D[s+1], D[s] * (k+s+1))
                deficit = opt[y] - supplied
                assert deficit >= 0
                expected = s == 2 and y == u and z.count(2) == 2 and z.count(1) == k-2
                if expected:
                    assert (opt[y], supplied, deficit) == (6, R(16, 3), R(2, 3))
                    deficits.append(z)
                else:
                    assert deficit == 0
            if s:
                # The T_h marks and positive optimal skip supports coincide on H.
                assert {x for x in HH if contained(x, z)} == (set(opt) & HH)
                for x in HH:
                    i = holes[x]
                    assert laws[s+1][add(z, i)][x] == opt[x]
    assert len(deficits) == k*(k-1)//2

    def triangular_key(y):
        support = tuple(i for i in letters if y[i])
        return (len(support), support, k-y[support[0]])
    for s in (1, 2):
        for y in basis:
            d = min(i for i in letters if y[i])
            z = add(y, *([d]*s))
            assert y in skip[s][z] and set(skip[s][z]) <= basis
            assert all(x == y or triangular_key(x) < triangular_key(y) for x in skip[s][z])

    for (i, j), x in h.items():
        others = [g for g in letters if g not in (i, j)]
        YY = {g: add(sub(x, g), i) for g in others}
        for s in (1, 2):
            Z = [tuple(a+b for a, b in zip(x, v)) for v in hist(k, s)]
            all_ans = set.intersection(*(set(laws[s+1][add(z, i)]) for z in Z))
            all_skips = set.intersection(*(set(skip[s][z]) for z in Z))
            assert all_ans == {u, x, *YY.values()} and all_skips == {x}
            assert (set(skip[s][add(x,*([j]*s))]) & (HH | {u})) == {x}
            for g, y in YY.items():
                z = add(x, *([g]*s))
                assert (set(skip[s][z]) & (HH | {u})) == {x, h[i,g]}
                ans = laws[s+1][add(z, i)]
                assert (ans[x], ans[y]) == (s+1, 1)
                compatible = {w for w in HH if contained(sub(y,i), w)}
                assert compatible == {x, h[g,j]}
        assert skip[0][x][x] == 1
        z = add(x, i)
        read = laws[2][add(z, i)] - skip[1][z]
        assert read[u] == 1 and read[x] == 0 and all(read[y] == 1 for y in YY.values())
        assert laws[2][add(x,j,i)][x] == laws[3][add(x,j,i,i)][x] == 3
        assert (laws[3][add(x,i,i,i)] - skip[2][add(x,i,i)])[u] == 0

        # Test Δ from direct stop laws. All denominators absorbed as in proof.
        def delta(z, b):
            return skip[2][add(z,b)][u] - R(4,3) * laws[2][add(z,b)][u]
        C, Ui, Uj = add(x,j), add(u,i), add(u,j)
        assert delta(C,i) == delta(Ui,i) == 0 and delta(Uj,i) == R(2,3)
        assert laws[2][add(Uj,i)][u] - R(laws[2][add(C,i)][u], 3) == laws[2][add(Ui,i)][u] == 3
        assert laws[2][add(Uj,i)][x] == R(laws[2][add(C,i)][x], 3) == 1
        assert skip[1][Uj][u] == skip[1][Ui][u] == 3
        for g in others:
            assert delta(add(x,g),i) == R(2,3)
        # For a state reached with i missing, possible answers on i have i count <=1.
        filtered = lambda z: {y for y in laws[2][add(z,i)] if y[i] <= 1}
        assert filtered(Ui) == {u}
        for g in others:
            for z, w in it.product([C, Uj], [add(h[i,g],g),add(u,g)]):
                assert filtered(z) & filtered(w) == {u}
        # At zero excess, two available starts with different holes cannot skip together.
        assert R(2,k+1) + (k-1)*R(1,k+1) == 1
        for g in others:
            assert {y for y in laws[1][add(x,i)] if y[i] and y[g] == 0} == {h[g,j]}
            assert {y for y in laws[1][add(x,i)] if y[i] and y in laws[1][add(u,i)]} == {u}
            z = add(x,g)
            assert laws[2][add(z,i)][x] == 2 and delta(z,i) == R(2,3)
            assert (set(skip[1][z]) & HH) == {x,h[i,g]}
        assert (laws[2][add(Ui,i)]-skip[1][Ui])[u] == 0
        assert (laws[2][add(Uj,i)]-skip[1][Uj])[u] == 1
        assert (laws[2][add(C,i)]-skip[1][C])[u] == 3
    print('K=%s tested %d final laws, %d triangular B rows, %d h, %d reservoir maxima, at eta=2/3' %
          (k, len(laws[3]), len(basis)*2, len(HH), len(deficits)))


def scalar(k):
    M, d = k + 3, k*(k-1)
    for first, last in [(0,0), (1,0), (0,1)]:
        beta = (R(2) - R(last,2))/M
        assert R(k-2*first,1)*M/3 >= 2  # equal only at k=3 and first=1
        assert (R(k-2*first)*M/3 == 2) == (k == 3 and first == 1)
        assert 1 - 2*beta/(k-first) > 0
        assert beta * (k-2*first)*M / (3*(k-first)) == {
            (0,0):R(2,3), (1,0):R(2*(k-2),3*(k-1)), (0,1):R(1,2)
        }[first,last]
    if k <= 5:
        assert (1-R(3*k, 2*M))*M/3 == R(6-k,6)
    for m in range(k):
        assert k-1-m + math.comb(m,2) >= k-2
        assert k-1-m + m*max(0,m-2) >= k-3
    # Minimize the numerical relaxations independently over B and E=0,1.
    # Larger E keeps the same cost for nonexceptional groups and adds more states.
    plateau, medium, small = [], [], []
    for b in range(k+1):
        for e in [0,1]:
            first = b + e + (k-b)*(k-2 if e else k-1)
            need = R(d + (k-b)*(k-3) + 2*b + 2*e, 4)
            plateau.append(max(first, need))
            medium.append(max(first, R(d + b + e,2)))
            small.append((e, b, first + R(b*(k-1),2)))
    assert math.ceil(min(plateau)) >= math.ceil(R(k*(k+1),4))
    assert min(medium) >= R(d,2)+R(d,4*k-6)
    if k <= 5:
        threshold = {3:5,4:9,5:16}[k]
        exceptions = [(e,b,v) for e,b,v in small if v < threshold]
        assert exceptions == {3:[(1,0,4)], 4:[], 5:[(0,5,15)]}[k]


if __name__ == '__main__':
    if not __debug__: raise SystemExit("Enable assertions")
    for k in range(3,8):
        test_k(k)
    for k in range(3,301):
        scalar(k)
    eta = R(1,6)
    assert R(2,3)-eta > eta*(8+eta)/(8-eta)
    assert R(2,3)/math.comb(8,5) == R(1,84)
    print('K=3..300 local inequalities and group counts OK. K=5 equality-case estimate OK.')
