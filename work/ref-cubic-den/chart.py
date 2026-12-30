"""Finite exact arithmetic for dimensions 33 through 48. Run verify.py.
All coordinates and weights are integers scaled by R. No floating-point
decision in the search for weights is trusted by this verifier.
"""
from functools import lru_cache
if not __debug__: raise SystemExit('enable assertions')
R=2**40
J=1024
PLO,PHI=-433,159
assert 3*(J+PLO)**2<J*J and 3*(J+PLO+1)**2>J*J
assert 3*(J+PHI)**2>4*J*J
def ceildiv(x,y):return -(-x//y)
def inv(a,b,mid=False):
    """Floor R*Z(a/b) or R*W(a/b), W inverse of w-w^3."""
    def f(i):
        return i*(R*R-i*i) if mid else i*(R+i)*(2*R+i)
    l,r=(-R//2,R//2) if mid else (0 if a>=0 else -(R//3),16*R)
    # Negative inputs for Z in [-.251,0], positive inputs up to T=3456.
    v=a*R**3
    assert b>0 and f(l)*b<=v<f(r)*b
    while r-l>1:
        i=(l+r)//2
        if f(i)*b<=v:l=i
        else:r=i
    return l
def ybound(k,T):
    """Ceiling for L(b*P(k/J))/b when b<=6/T and b<H/6."""
    P=k*(J+k)*(2*J+k)
    if k<=0:
        return ceildiv(-inv(-6*P,T*J**3)*T,6)
    if 27*(6*P)**2>=4*(T*J**3)**2:
        return ceildiv(11*P*R,10*J**3)
    # Invert L on [0,1-1/sqrt(3)] by maintaining a test for staying on it.
    v=6*P*R**3
    l,r=0,R//2
    while r-l>1:
        i=(l+r)//2
        if 3*(R-i)**2>=R*R and i*(R-i)*(2*R-i)*T*J**3<=v:l=i
        else:r=i
    return ceildiv(r*T,6)
@lru_cache(None)
def static(k):
    u=k*R//J
    P=k*(J+k)*(2*J+k)
    s=inv(9*P,125*J**3)+1
    d=inv(13*P,20*J**3)
    gap=R+inv(13*P,20*J**3,True)+1+d+1 if k<=PHI else None
    return u,P,s,-d+R//(J*J),gap
def ranges():
    lo=93
    while lo<3456:
        hi=min(3456,lo+lo//20)
        yield lo,hi
        lo=hi
def chart(lo,hi):
    def time(T):
        epsilon=ceildiv(R*(hi-lo)**2,2*lo*lo)
        return (0,R-inv(9*T,125),R-inv(T,1),inv(13*T,20)+1-R+epsilon)
    C=(time(lo),time(hi))
    F={};G={};gap={}
    for k in range(PLO,J+1):
        u,P,s,d,g=static(k)
        if g is not None:gap[k]=g
        F[k]=ybound(k,lo),s,u,d
        if k>=0:
            neg=ceildiv(-R*P*(hi**2*J**6+36*P**2),hi**2*J**9)
            G[k]=neg+5*R//(J*J),s,u,d
    return C,F,G,gap
def upper(data,box,w):
    C,F,G,gap=data
    p0,p1,q0,q1=box
    a,m,v=w
    assert min(a,m,v)>=0 and p0<=q1
    def dot(r):return a*r[0]+m*r[1]+v*r[2]+R*r[3]
    fmax=max(dot(F[k]) for k in range(p0,q1+1))
    gmax=max(dot(G[k]) for k in range(q0,J+1))
    return max(map(dot,C))+R*gap[p1]+dot(G[J])+3*gmax+max(29*fmax,44*fmax)
def children(box):
    p0,p1,q0,q1=box
    if 9*(p1-p0)>5*(q1-q0):
        k=(p0+p1)//2
        assert p0<k<p1
        return (p0,k,q0,q1),(k,p1,q0,q1)
    k=(q0+q1)//2
    assert q0<k<q1
    return (p0,p1,q0,k),(p0,p1,k,q1)
