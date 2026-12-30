"""Independent central-window certificate. Run under nice -n 15 python3 -IBS."""
from math import comb, factorial, prod, gcd
from fractions import Fraction as Q
import sys
from time import process_time

def require(test, *msg):
    if not test:
        raise ArithmeticError(*msg)

def gaps(D):
    # t in grid units. Logarithmic derivative is strictly decreasing.
    L = 1 << 16
    A = 1 << 60
    def bound(k):
        a,b = k*L,(k+1)*L
        while True:
            x=(a+b)//2
            l=sum(A//(x-j*L) for j in range(D))
            u=l+D
            if b-a==2: break
            if l>=0: a=x
            elif u<=0: b=x
            elif sum(Q(1,x-j*L) for j in range(D))>0: a=x
            else: b=x
        v=prod(abs(x-j*L) for j in range(D))
        error=max(u,-l)
        require(0<=error<A,D,k)
        # log |p| tangent over distance <=1 grid unit, exp(r) <= 1/(1-r).
        return v, (v*A+A-error-1)//(A-error)
    half=[bound(k) for k in range(D//2)]
    ext=factorial(D)*L**D
    vals=half+half[::-1]+[(ext,ext)]
    scale=half[-1][0]//(1<<58)
    return [(v//scale,(w+scale-1)//scale) for v,w in vals]

def paths(D,i):
    K=D//2
    # Visit likely useful triples first. Any successful one suffices.
    roots=sorted(range(D), key=lambda r: (abs(r-i), r))
    second=sorted(range(D), key=lambda r: (abs(r-K),r))
    for a in roots:
        for b in second:
            c=D-a-b
            if 0<=c<D:
                yield a,b,c

def check(D):
    K=D//2
    H=sum(Q(1,j) for j in range(1,D))
    P=gaps(D)
    C=[comb(D-1,j) for j in range(D)]
    B=[(-1)**j*c for j,c in enumerate(C)]
    counts=[0,0,0,0,0]
    cases=[]
    def cert(i,a,b):
        for u,v,w in paths(D,i):
            left=B[u]*a[0]+B[v]*a[1]+B[w]*a[2]
            right=B[u]*b[0]+B[v]*b[1]+B[w]*b[2]
            if left*right<0: continue
            if not left and (a[0]+a[1] or a[2]): continue
            if not right and (b[0]+b[1] or b[2]): continue
            if left==right==0: return 'mirror'
            k=(u,v,w)
            positive=(left+right)<0 # q>0 iff derivative negative
            for r in range(3):
                if a[r]*b[r]<=0 or (a[r]*B[k[r]]>0)!=positive: continue
                sign=1 if positive else -1
                for delta in (-1,1):
                    g=k[r] if delta>0 else k[r]-1
                    if not (0<=g<D-1): continue
                    def safe(t):
                        for z in range(3):
                            if r==z or t[z]==0: continue
                            up=delta*sign*t[z]*B[k[z]]>0
                            f=k[z] if up else k[z]-1
                            if f<0:
                                if 2*abs(t[z])*P[g][1] > abs(t[r])*P[-1][0]:return False
                            elif f==g or f+g==D-2:
                                if abs(t[z])>abs(t[r]):return False
                            elif abs(t[z])*P[g][1]>abs(t[r])*P[f][0]:return False
                        return True
                    if safe(a) and safe(b):return k,r,delta
        return None
    def cover(i,j,eps,s,l,h,depth=0):
        def vec(y):
            d,n=y.denominator,y.numerator
            return C[s]*d,eps*C[s]*n,(-1)**j*(C[i]*d-C[j]*n)
        a,b=vec(l),vec(h)
        found=cert(i,a,b)
        if found is not None:
            counts[1]+=1
            counts[2]=max(counts[2],depth)
            if D<=17:cases.append((i,j,depth,found))
            return True
        if depth>=16 or l==h:
            print("NO-CERT",D,i,j,l,h,a,b,flush=True)
            return False
        mid=(l+h)/2
        return cover(i,j,eps,s,l,mid,depth+1) and cover(i,j,eps,s,mid,h,depth+1)
    # Exact central windows partition the coefficient interval by the first
    # possible upper traversal. Work on OUTER rational bounds for each cell.
    for i in range(K):
        for j in (K-1,K):
            s=D-i-j
            eps=(-1)**(j-i+1)
            lo=max(1/(8*D*H),Q(P[K][0],P[i-1][1]), Q(C[i],C[j]+C[s]))
            hi=min(Q(1),Q(P[K][1],P[i][0]))
            if C[j]>C[s]: hi=min(hi,Q(C[i],C[j]-C[s]))
            if lo>hi:
                counts[3]+=1
                continue
            counts[0]+=1
            if not cover(i,j,eps,s,lo,hi): counts[4]+=1
    if D<=17: print("paths",D,cases)
    return counts

if __name__=="__main__":
    start=process_time()
    total=[0]*5
    for D in range(int(sys.argv[1]),int(sys.argv[2])+1,2):
        result=check(D)
        print(D,*result,round(process_time()-start,2),flush=True)
        for k,r in enumerate(result):
            total[k]=max(total[k],r) if k==2 else total[k]+r
    print("cells certificates maxdepth empty failed",*total)
    require(not total[-1])
