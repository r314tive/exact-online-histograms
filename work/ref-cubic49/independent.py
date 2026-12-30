"""Alternative cubic certificate. Run from here with nice -n 15 python3 -IBS independent.py.
Only the supplied rectangle tree and weights are read. Scalar bounds use
integer Newton proposals checked by polynomial substitution, and chords
and tangents. See REVIEW.md for the real-variable implications.
"""
from pathlib import Path
from fractions import Fraction as Q
import zlib

if not __debug__:
    raise RuntimeError("Assertions required")
S = 10**15                      # scalar precision, independent of weights
D = 2**40                       # input weight denominator
J = 1024                        # input knot denominator


def up(n, d):
    assert d > 0
    return -((-n) // d)


def Z(n, d=1):
    """floor(S*Z(n/d)). Solve y^3-y=n/d for y=1+Z(n/d)."""
    assert d > 0
    k = (2 if n <= 6*d else 17)*S
    v = n*S**3
    for _ in range(50):
        if (k**3-k*S*S)*d <= v:
            break
        k = (2*k**3*d+v)//((3*k*k-S*S)*d)
    assert k > 0 and 3*k*k > S*S
    assert (k**3-k*S*S)*d <= v < ((k+1)**3-(k+1)*S*S)*d
    return k-S


def W(n, d=1):
    """floor(S*W(n/d)). Newton from 0, then check both endpoints."""
    assert d > 0
    k, v = 0, abs(n)*S**3
    for _ in range(50):
        u = (v-2*k**3*d)//((S*S-3*k*k)*d)
        if u == k:
            if ((k+1)*S*S-(k+1)**3)*d <= v:
                k += 1
            break
        k = u
    if n < 0:
        k = -k-int((k*S*S-k**3)*d != v)
    assert 3*max(k*k,(k+1)**2) < S*S
    assert (k*S*S-k**3)*d <= n*S**3 < ((k+1)*S*S-(k+1)**3)*d
    return k


def tangent(y, n, d):
    """An upper bound for S*Z(n/d), tangent at (y/S)^3 - y/S."""
    assert y > 0 and 3*y*y > S*S and d > 0
    return up(2*y**3*d+n*S**3, d*(3*y*y-S*S))-S


def P(i, j):
    return (i+j)**3-(i+j)*j*j


def P1(i, j):
    return 3*(i+j)**2-j*j


def times():
    l = 93
    while l < 3456:
        h = min(l*21//20,3456)
        assert h > l
        yield l,h
        l = h


def rectangles(stream, level=0, a=-433, b=159, c=0, d=J):
    """Read preorder tree. Right child precedes left in the file."""
    assert -433 <= a < b <= 159 and 0 <= c < d <= J and level < 32
    if a > d:
        yield (a,b,c,d), None
        return
    op = next(stream)
    if op == 87:                     # 'W'
        weights = tuple(int.from_bytes(bytes(next(stream) for i in range(8)),'big')
                        for j in range(3))
        yield (a,b,c,d), weights
        return
    assert op == 83                  # 'S'
    if (b-a)*9 > (d-c)*5:
        m = (a+b)//2
        yield from rectangles(stream,level+1,m,b,c,d)
        yield from rectangles(stream,level+1,a,m,c,d)
    else:
        m = (c+d)//2
        yield from rectangles(stream,level+1,a,b,m,d)
        yield from rectangles(stream,level+1,a,b,c,m)


def static_bounds():
    """Common chord knots for +f_a. For -f_d take a tangent on each cell."""
    base, gap, negfd = {}, {}, {}
    N = 2*J
    for i in range(-433,J):
        m = 2*i+1
        z = Z(13*P(m,N),20*N**3)
        for k,sign in ((i,-1),(i+1,1)):
            v = sign*P1(m,N)
            y = S+z+int(v>0)
            den = 20*N**3*(3*y*y-S*S)
            assert den > 0
            lo = z+(13*v*S**3)//den
            negfd[k] = max(-lo,negfd.get(k,-lo))
    for k in range(-433,J+1):
        p = P(k,J)
        assert S*k % J == 0
        base[k] = Z(9*p,125*J**3)+1, k*S//J, D*negfd[k]
        if k <= 159:
            gap[k] = S+W(13*p,20*J**3)+Z(13*p,20*J**3)+2
    return base,gap


def negw_bounds(h):
    """At b0=6/h take successive tangents of -W and P at each midpoint."""
    N = 2*J
    out = {}
    for i in range(J):
        m = 2*i+1
        w = W(6*P(m,N),h*N**3)
        assert w >= 0
        for k,sign in ((i,-1),(i+1,1)):
            q = P(m,N)+sign*P1(m,N)
            t = up(2*w**3*h*N**3-6*S**3*q,6*N**3*(S*S-3*w*w))
            out[k] = max(t,out.get(k,t))
    return out


def lower_knot(l,k):
    """Upper bound for L(bP(u))/b by convex scaling at the knot u=k/J."""
    p = P(k,J)
    if l == 93:
        # H/6 < 64151/10^6, so just the last knot needs the global ratio.
        if k == J:
            return up(33*S,5)
        a,b = 64151,10**6
    else:
        a,b = 6,l
    assert 27*(a*p)**2 < 4*(b*J**3)**2
    return up(-b*Z(-a*p,b*J**3),a)


def cover():
    assert 243*64151**2 > 10**12
    assert 3*(J-433)**2 < J*J < 3*(J-432)**2
    assert 3*(J+159)**2 > 4*J*J
    assert 27*(13*P(159,J))**2 < 4*(20*J**3)**2
    payload = (Path(__file__).resolve().parents[1]/'ref-cubic-den'/'weights.z').read_bytes()
    stream = iter(zlib.decompress(payload))
    base, gap = static_bounds()
    cells = leaves = skipped = 0
    worst = None
    for l,h in times():
        cells += 1
        area = 0
        y = S+Z(13*(l+h),40)
        C = [(S-Z(9*t,125),S-Z(t),D*(tangent(y,13*t,20)-S)) for t in (l,h)]
        F = [(lower_knot(l,k), *base[k]) for k in range(-433,J+1)]
        negw = negw_bounds(h)
        G = [(negw[k], *base[k]) for k in range(J+1)]
        fixed = (up(-W(36,h)*h,6), *base[J])
        for (a,b,c,d),w in rectangles(stream):
            area += (b-a)*(d-c)
            if w is None:
                skipped += 1
                continue
            assert b >= -432
            leaves += 1
            A,m,v = w
            def mx(rows):
                return max(A*i+m*j+v*k+t for i,j,k,t in rows)
            tail = mx(F[a+433:d+434])
            head = mx(G[c:])
            constant = max(m*j+v*k+t for j,k,t in C)+D*gap[b]
            val = constant+mx((fixed,))+3*head+max(29*tail,44*tail)
            assert val < 0, (l,h,a,b,c,d,w,val)
            if worst is None or val > worst[0]:
                worst = val,(l,h,a,b,c,d),w
        assert area == (159+433)*J
    assert next(stream,None) is None
    print('cover time slabs, weighted leaves, discarded leaves',cells,leaves,skipped)
    print('upper numerator and box (l,h,a,b,c,d), weights',worst)
    print('upper denominator',D*S)


def z(t):
    return Z(t.numerator,t.denominator)


def w(t):
    return W(t.numerator,t.denominator)


def zhigh(t, center):
    return tangent(S+z(center),t.numerator,t.denominator)


def obstruction(B,E,p):
    print('witness B, E, p',B,E,p)
    assert 0 < p < E < B < Q(1,60) and 6*E < Q(1,25)
    assert 6*p/B < Q(3,10)
    assert 2*(B+19*E+29*p) < Q(1,3)
    assert Q(3,5)*(B+19*E)+58*p < Q(1,6)
    assert 16*E*Q(3,5) < Q(1,11)
    assert Q(1,2)-29*p > 0 and Q(1,4)-2*p-(B+19*E)/2 > 0
    nlo = -(w(6*B)+1)-3*(w(6*E)+1)-16*(z(-6*E)+1)-29*(z(6*p)+1)
    assert nlo > 0
    print('negative face lower bound',nlo,'/',S)
    def both(t,m):
        r = S+z(B*t)+19*z(E*t)+29*z(-p*t)-zhigh(t,m)
        j = z(t)-(w(p*t)+1)-zhigh(B*t,B*m)-19*zhigh(E*t,E*m)-28*zhigh(-p*t,-p*m)
        return r,j
    def certify(l,h,depth=0):
        m = (l+h)/2
        vals = [min(L,U) for L,U in zip(both(l,m),both(h,m))]
        if min(vals) > 0:
            yield l,h,*vals
            return
        assert depth < 22
        for i in range(3):
            yield from certify(l+(h-l)*i/3,l+(h-l)*(i+1)/3,depth+1)
    end, count, bound1,bound2 = Q(1),0,S,S
    for a,b,r,j in certify(Q(1),6/B):
        assert a == end < b
        end = b
        count += 1
        bound1 = min(bound1,r)
        bound2 = min(bound2,j)
    assert end == 6/B
    print('positive branch, closed intervals, lower numerators, denominator',count,bound1,bound2,S)


if __name__ == '__main__':
    cover()
    obstruction(Q(16449207,10**9),Q(5325045,10**9),Q(765405,10**9))
    print('PASS')
