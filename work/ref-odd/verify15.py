"""Finite bridge for the odd endpoint proof. Run with python3 -IBS verify.py.
All decisions use integers or fractions. Reading no external files is required.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm

def bounds(D, bits=16):
    """Integer bounds on maxima under one common scale. Last entry is D."""
    K, L = (D-1)//2, 1 << bits
    def product(k, a, b):
        n = 1
        for j in range(D):
            n *= (k-j)*L+b if j <= k else (j-k)*L-a
        return n
    def gap(k):
        a,b = 0,L
        for _ in range(bits):
            z = (a+b)//2
            n,d = 1,0
            for j in range(D):
                w = (k-j)*L+z
                d,n = n+w*d,w*n
            if n*d > 0: a = z
            else: b = z
        return max(product(k,a,a),product(k,b,b)),product(k,a,b)
    out = [gap(k) for k in range(K)]
    out += out[::-1]
    out += [(factorial(D)*L**D,)*2]
    # Round outwards to keep subsequent numbers short.
    unit = max(1,min(p for p,q in out) >> 55)
    return [(p//unit, (q+unit-1)//unit) for p,q in out]

def row_intervals(D,B):
    """Inward intervals for the two upper-gap traversals, including i=0."""
    K = (D-1)//2
    def ratio(i,j,upper):
        if i==j or i+j==D-2: return F(1)
        return F(B[i][int(upper)], B[j][1-int(upper)])
    for i in range(K+1):
        for j in range(max(1,i),K+1):
            lo = ratio(j,i-1,True) * (F(11,10) if i==0 else 1)
            hi = min(F(1),ratio(j-1,i,False))
            if lo <= hi: yield i,j,D-i-j,lo,hi

def path(D,B,C,sign,corners):
    """One path for every direction (1, sign*y, z) in the convex hull."""
    points = []
    for y,z in corners:
        scale = lcm(y.denominator,z.denominator)
        points.append((scale,int(sign*y*scale),int(z*scale)))
    for k1 in range(D):
        for k2 in range(D-k1+1):
            k = (k1,k2,D-k1-k2)
            if max(k)>=D: continue
            b = tuple((-1)**w for w in k)
            d = tuple(sum(b[i]*C[k[i]]*a[i] for i in range(3)) for a in points)
            for i in range(3):
                if any(points[0][i]*a[i] <= 0 for a in points): continue
                q = b[i]*(1 if points[0][i]>0 else -1)
                # The single point (1,-1,0) is realized by reflection.
                if any(q*dd>0 or (dd==0 and point!=(1,-1,0)) for point,dd in zip(points,d)): continue
                for delta in [1,-1]:
                    g = k[i]-(delta < 0)
                    if g<0 or g>D-2: continue
                    ok = True
                    for a in points:
                        for r in range(3):
                            if r==i or not a[r]: continue
                            f = k[r]-(delta*q*b[r]*a[r] < 0)
                            if g==f or g+f==D-2:
                                ok &= abs(a[r])<=abs(a[i])
                            else:
                                cap = B[-1][0]//2 if f<0 else B[f][0]
                                ok &= abs(a[r])*B[g][1]<=abs(a[i])*cap
                    if ok: return True
    return False

def verify(D):
    K = (D-1)//2
    H = sum(F(1,k) for k in range(1,D))
    C = [comb(D-1,k) for k in range(D)]
    # Constants and endpoint checks in the dimension-uniform small-entry lemma.
    U = D*(D+1)
    T = 5*U
    mu = F(6,D**5)
    assert 3*H*T*mu < F(95,1000) and T*mu < F(1,100)
    for x in [F(7,10),F(13,10)]:
        y = F(1,factorial(D-1))
        for r in range(D):
            y *= x-r
        assert abs(y)>T*mu
    B = bounds(D)
    rows = list(row_intervals(D,B))
    count,leaves,chains = 0,0,0
    for sign in (-1,1):
        selected = [(i,j,s,l,h) for i,j,s,l,h in rows if (-1)**(j-i)==-sign]
        # m=4 or m>=5. In the latter group only three residual slots needed.
        for r,eta in [(2,1/(12*D*H)),(3,F(6,D**5))]:
            at = F(1)
            windows = [(h,l) for i,j,s,l,h in selected
                       if j>=3 and 2<=s<=r*(j-1)-2]
            # The exact upper endpoint for (i,j) equals the exact
            # lower one for (i+1,j-1). Merge across rounding gaps.
            avail = {(i,j):(l,h) for i,j,s,l,h in selected if j>=3 and 2<=s<=r*(j-1)-2}
            for (i,j),(l,h) in avail.items():
                if (i+1,j-1) in avail:
                    windows.append((avail[i+1,j-1][1],l))
            for h,l in sorted(windows, reverse=True):
                if h<at: break
                if l<at:
                    at = l
                    chains += 1
                if at<=eta: break
            if at>eta: raise ValueError(('multi',D,sign,r,at,eta))
        # m=3, force equality on every valid pair of traversals.
        eta = 1/(8*D*H)
        events = {eta:[], F(1):[]}
        for i,j,s,l,h in selected:
            l = max(l,eta)
            if s>j-1 or l>=h: continue
            row = (i,j,F((-1)**j*C[i],C[s]),F(-(-1)**j*C[j],C[s]))
            events.setdefault(l,[]).append((1,row))
            events.setdefault(h,[]).append((-1,row))
        active = {}
        def cover(l,h,a,b,linear,depth=0):
            nonlocal leaves
            if linear: corners=[(l,a+b*l),(h,a+b*h)]
            else: corners=[(y,z*y) for y in [l,h] for z in [a,b]]
            if path(D,B,C,sign,corners):
                leaves += 1
                return
            if depth>=18 or (linear and l==h):
                raise ValueError(('plane',D,sign,corners))
            if linear or (h-l)*2>=(b-a)*h:
                mid=(l+h)/2
                cover(l,mid,a,b,linear,depth+1)
                cover(mid,h,a,b,linear,depth+1)
            else:
                mid=(a+b)/2
                cover(l,h,a,mid,False,depth+1)
                cover(l,h,mid,b,False,depth+1)
        ends = sorted(events)
        for l,h in zip(ends,ends[1:]):
            count += 1
            for op,row in events[l]:
                if op==1: active[row]=True
                else: del active[row]
            if not active:
                cover(l,h,F(-1),F(1),False)
                continue
            _,_,u0,v0 = next(iter(active))
            lo,hi = l,h
            for _,_,u,v in active:
                # Affine inequality a + b*y <= 0. Enforce beta=beta0, |beta|<=y.
                for a,b in [(u-u0,v-v0),(u0-u,v0-v),(u,v-1),(-u,-v-1)]:
                    if b>0: hi=min(hi,-a/b)
                    elif b<0: lo=max(lo,-a/b)
                    elif a>0: lo,hi=F(1),F(0)
                if lo>hi: break
            if lo<=hi:
                if sign==-1 and lo==hi==1 and u0+v0==0: continue
                cover(lo,hi,u0,v0,True)
    return count,leaves,chains

if __name__=='__main__':
    total=[0,0,0]
    for D in range(15,199,2):
        result=verify(D)
        print(D,*result,flush=True)
        for k,v in enumerate(result): total[k]+=v
    print('PASS 92 odd degrees 15..197 / plane cells, extra paths, multi windows:',*total)
