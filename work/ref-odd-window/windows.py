"""Independent exact missed-line check, no imports from nearby verifiers.
All decisions use integers or fractions. The half-width of sampled grid
enclosures of inverse branches is at most 2**-36. No root approximation is
used for deciding strict inequalities outside those enclosures.
"""
from fractions import Fraction as R
from functools import lru_cache
from math import comb, factorial, prod

assert __debug__
ROWS = [(5,27,27,'0.0056'), (5,28,33,'0.004'), (5,34,48,'0.0013'),
        (5,49,53,'0.0008'), (5,54,54,'0.000715'),
        (7,56,75,'0.0005'), (7,76,78,'0.0003125'), (7,79,79,'0.0003')]
S = 2**36

def P(x):
    return x * prod(1 + R(x) / j for j in range(1, D))

def p(x):
    return -P(-x)

def derivative(x):
    return p(x) * sum(1 / (x-j) for j in range(D))

def inverse_interval(t, lo, hi, root=0, sign=1):
    """Integer enclosure divided by S for displacement from root, p(root+u)=t.
    For root=0 and sign=0 use P(u)=t instead.
    """
    lhs = t.denominator
    rhs = t.numerator * factorial(D-1) * S**D
    kernel = tuple(S * (root-j if sign else j) for j in range(D))
    def diff(u):
        return (sign or 1) * (lhs * prod(u+h for h in kernel) - rhs)
    assert diff(lo) <= 0 <= diff(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if diff(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi

def inverse_P(t):
    return inverse_interval(t, 0, S*2*D, sign=0)

def bounded_and_roots():
    # Gate I. First coordinate in [0,D-1], take nearest root.
    # Gate II. Root branches for -1 <= first coordinate < 0.
    # Every p' zero belongs to its own gap by Rolle.
    small = R(1,4) / 2
    assert P(small) < R(1,4)
    factors = []
    for k in range(D):
        for direction in (-1, 1):
            t = k + direction*rad
            assert (-1)**k * derivative(t) > 0
            assert (-1)**k * direction * p(t) > D*v
        A = R(21,20) if k == 0 else E
        factors.append(A)
        # Tiny tail-input bound from the shifted-root product.
        assert A*v/4 < r < rad
        assert A*prod(1-r/abs(k-j) for j in range(D) if j!=k) > comb(D-1,k)
        # First slot |p(j+delta)| <= 2|delta| on nearest half-gap.
        if 0 < k < D-1:
            assert prod(1+R(1,2*abs(k-j)) for j in range(D) if j!=k) < 2*comb(D-1,k)
    assert R(1,2) + U*E*v/4 < 1
    assert 2*(U*factors[0]+D*E)*v < 1
    assert v*P(small)/small * (U*factors[0]+D*E) < 1
    # Positive-root total J >= D+3 on the left exterior.
    assert (D+3)*(1-rad) >= D+1
    assert D+2 < L

def partitions(j, limit):
    if not j:
        yield ()
    for k in range(min(limit,j), 0, -1):
        for rest in partitions(j-k,k):
            yield (k,) + rest

@lru_cache(None)
def left_shifts(s):
    if s == 0:
        return [(0,0)]*D
    w = v*P(s)
    B = int(S*rad)
    return [inverse_interval(w,-B,B,k,(-1)**k) for k in range(D)]

def left(J, parts, a=R(0), b=R(1), depth=0):
    """J<=D needs negative defect, J>D positive. Evaluate the worst n in each row."""
    assert depth < 40, (D,L,U,J,parts,a,b)
    if a==0 and b<=R(1,8) and J==D:
        return 1,depth
    upper = J<=D
    points = [left_shifts(a), left_shifts(b)]
    n = U if upper else L
    z = (n-len(parts))*points[upper][0][upper]
    z += sum(points[upper ^ (k%2)][k][upper] for k in parts)
    defect = (J-D-(a if upper else b))*S+z
    if (defect<0 if upper else defect>0):
        return 1,depth
    mid = (a+b)/2
    x,h = left(J,parts,a,mid,depth+1)
    y,i = left(J,parts,mid,b,depth+1)
    return x+y, max(h,i)

def linearprod(factors):
    out=[R(1)]
    for a,b in factors:
        y=[R(0)]*(len(out)+1)
        for i,c in enumerate(out):
            y[i] += a*c
            y[i+1] += b*c
        out=y
    return out

def sturm():
    # Right exterior when all tails are on the left exterior.
    # Independent use of the Sturm count of v*p(D+L*y)-P(y).
    a = linearprod((j,L) for j in range(1,D+1))
    b = linearprod((j,1) for j in range(D))
    f = [v*x-y for x,y in zip(a,b)]
    assert len(f)==D+1 and f[-1] and f[0]>0 and sum(f)>0
    seq = [f,[i*f[i] for i in range(1,len(f))]]
    while True:
        t = seq[-2][:]
        den = seq[-1]
        while len(t)>=len(den):
            offset = len(t)-len(den)
            c=t[-1]/den[-1]
            for i,val in enumerate(den):
                t[i+offset]-=val*c
            while t and not t[-1]:
                t.pop()
        if not t:
            break
        seq.append([-u/abs(t[-1]) for u in t])
    assert len(seq[-1])==1
    def changes(values):
        signs = [x>0 for x in values if x!=0]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    v0,v1 = changes(f[0] for f in seq),changes(sum(f) for f in seq)
    assert v0==v1
    return v0,v1

def gap(a,b,depth=0):
    # A non-left tail x in an odd gap. The other tails are >= -Y(w).
    # w=-p(x) has a single maximum and lower bound min(w(a),w(b)).
    assert depth<40, (D,U,a,b)
    lo = min(-p(a),-p(b))
    if a.denominator!=1 and derivative(a)>=0:
        hi = -p(a)
    elif b.denominator!=1 and derivative(b)<=0:
        hi = -p(b)
    else:
        hi = prod(max(abs(a-j),abs(b-j)) for j in range(D))/factorial(D-1)
    assert 0<=lo<=hi
    if hi <= eps:
        return 1,depth
    lb = inverse_P(lo/v)[0] + (a-1)*S - (U-1)*inverse_P(hi)[1]
    if lb>0:
        return 1,depth
    c=(a+b)/2
    x,h = gap(a,c,depth+1)
    y,i = gap(c,b,depth+1)
    return x+y,max(h,i)

def run():
    global D,L,U,v,rad,r,E,eps
    total=0
    for D,L,U,val in ROWS:
        v=R(val)
        rad,r,E = (R(1,4),R('.02'),8) if D==5 else (R(1,8),R('.01'),25)
        bounded_and_roots()
        left_shifts.cache_clear()
        checks=[left(J,parts) for J in range(D+3) for parts in partitions(J,D-1)]
        x,h=zip(*checks)
        st=sturm()
        eps=R(1,1024)
        assert v*P((U-1)*eps)<eps
        gaps=[gap(R(k),R(k+1)) for k in range(1,D,2)]
        print('D=%d n=%d..%d v=%s partitions=%d leftLeaves=%d depth=%d Sturm=%s gapLeavesDepth=%s' %
               (D,L,U,v,len(x),sum(x),max(h),st,gaps),flush=True)
        # Outside the finite window, the same edge vector becomes realizable.
        if (D,L) in [(5,27),(7,56)]:
            parts=(1,)*6 if D==5 else (3,3,1,1)
            assert sum(parts)==D+1
            shifts=left_shifts(R(1))
            end=(L-1-len(parts))*shifts[0][1]+sum(shifts[k][1] for k in parts)
            assert end<0
            print('  lower neighbor n=%d J=D+1 left endpoint defect <= %s' % (L-1,R(end,S)))
        if (D,U) in [(5,54),(7,79)]:
            a=R(1,3)
            w=p(a)
            end=inverse_P(w/v)[1]+(D-2-a)*S-U*inverse_P(w)[0]
            assert end<0 and 0<w<D
            print('  upper neighbor n=%d mixed exterior defect <= %s' % (U+1,end/S))
        total+=U-L+1
    assert total==52
    print('PASS all',total,'dimensions, every first-coordinate branch, closed domain')

if __name__=='__main__':
    run()
