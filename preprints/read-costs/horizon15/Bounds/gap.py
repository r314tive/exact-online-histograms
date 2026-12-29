"""Integer certificate for excess > 1/10000 at D=15 with <=1024 states.
Run with python3 -IBS gap.py. No numerical packages or saved matrices.
"""
from fractions import Fraction
from math import comb, prod

ROWS = ("1222262523", "2334862444422", "243447224693582124")
COLS = ("9", "5", "48", "334", "33368", "0345630", "0232487700")
CUTS = (1175,1074,926,773,492,291,227,156,106,38)
COUNTS = (279,283,293,299,320,329,334,355,366,383)
Q = 180180000
SCALE = 1 << 64
M = 3*126
N = 426

def hist(t,m=5):
    if m == 1:
        yield (t,)
    else:
        for i in range(t+1):
            for u in hist(t-i,m-1):
                yield (i,)+u

def weights(start,strings):
    out = {}
    for t,digits in enumerate(strings,start):
        layer = list(hist(t))
        labels = [tuple(sorted(x,reverse=True)) for x in layer]
        table = dict(zip(sorted(set(labels)),map(int,digits),strict=True))
        out.update((x,table[k]) for x,k in zip(layer,labels))
    return out

def matrices():
    rx = weights(6,ROWS)
    wp = weights(0,COLS)
    assert len(rx)==1035 and min(rx.values())>0 and len(wp)==462
    by_tail = {}
    for p,w in wp.items():
        if w:
            by_tail.setdefault(p[1:],[]).append((p,w))
    tests = [pair for chain in by_tail.values() for pair in chain]
    assert len(tests)==N
    basic = list(hist(5))
    upper = Fraction()
    # Pack nonnegative integer rows into fixed-width lanes. Each entry
    # of Z^T R Z is at most Q^2 sum_x r_x, so carries cannot cross lanes.
    stride = 10
    assert Q*Q*sum(rx.values()) < 1 << (8*stride)
    accum = [0]*(M+N)
    for x,r in rx.items():
        start = (sum(x)-6)*126
        z = [0]*M
        z[start:start+126] = [prod(comb(i,j) for i,j in zip(x,y)) for y in basic]
        for chain in by_tail.values():
            nums = [prod(sorted(map(int.__add__,x,p))[:4]) for p,w in chain]
            lam = max(0,sum(v>0 for v in nums)-2)
            upper += r*lam
            for (p,w),v in zip(chain,nums):
                den = comb(sum(x)+sum(p)+1,5)
                assert Q%den==Q%20000==0
                shift = w-lam if v else 0
                upper += Fraction(r*shift**2,4*w)
                z.append((Q//den)*v*w - (Q//20000)*shift)
        assert len(z)==M+N and min(z)>=0 and max(z)<=Q
        packed = int.from_bytes(b''.join(v.to_bytes(stride,'little') for v in z),'little')
        for k,v in enumerate(z):
            if v:
                accum[k] += packed*(r*v)
    K = []
    for a in accum:
        b = a.to_bytes(stride*(M+N),'little')
        K.append([SCALE*int.from_bytes(b[i:i+stride],'little') for i in range(0,len(b),stride)])
    assert all(tuple(x)==y for x,y in zip(K,zip(*K)))
    return K,[w for p,w in tests],upper

def eliminate(K,end):
    # Congruence and a downward PSD correction at every nonzero pivot.
    n = len(K)
    positive = 0
    for i in range(end):
        lead = K[i]
        p = lead[i]
        if not p:
            continue
        positive += int(p>0)
        for k in range(i+1,n):
            row,b = K[k],lead[k]
            if b:
                row[k:] = [x-(b*y)//p for x,y in zip(row[k:],lead[k:])]
            row[k] -= n-i-1
    return positive

def check():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    K,weights,upper = matrices()
    print("upper coefficient",upper,flush=True)
    assert upper < 500000
    leading = eliminate(K,M)
    print("ordinary pivots",leading,flush=True)
    assert leading==M
    prev = 1024-126-630
    lower = 0
    for b,want in zip(CUTS,COUNTS,strict=True):
        H = [r[M:] for r in K[M:]]
        for k,w in enumerate(weights):
            H[k][k] -= (SCALE*Q**2*b*w+10**7-1)//10**7
        count = eliminate(H,N)
        print("threshold",b,"/ 10^7  positive directions >=",count,flush=True)
        assert count==want and count>prev
        lower += b*(count-prev)
        prev = count
    print("tail squared >",lower,"/ 10^7")
    assert lower==50293 and Fraction(lower,10**7)>Fraction(1,200)>upper/10000**2
    print("PASS worst excess > 1/10000 for <=1024 states through position 15")

if __name__=="__main__":
    check()
