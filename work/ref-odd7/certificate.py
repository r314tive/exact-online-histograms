"""Finite equal-tail certificates. All decisions use integers and fractions."""
from fractions import Fraction as F
from math import prod, comb, factorial
def require(b,ctx=None):
    if not b:
        raise ArithmeticError(ctx)
def p(x):
    return prod(F(x)-k for k in range(D))/factorial(D-1)
def P(x):
    return -p(-x)
def poly(a,b,negative=False):
    # Coefficients of p(a+b x), optionally negated
    c=[F(-1 if negative else 1,factorial(D-1))]
    for k in range(D):
        c=[u*(a-k)+v*b for u,v in zip(c+[0],[0]+c)]
    return c
def bernstein(c):
    return [sum(c[j]*F(comb(i,j),comb(D,j)) for j in range(i+1)) for i in range(D+1)]
def halves(b):
    left,right=[b[0]],[b[-1]]
    while len(b)>1:
        b=[(u+v)/2 for u,v in zip(b,b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return left,right[::-1]
def checkpoly(b,depth=0):
    if min(b)>0:
        return 1
    require(depth<30,(b,"positivity"))
    l,r=halves(b)
    return checkpoly(l,depth+1)+checkpoly(r,depth+1)
def inverse_P_upper(r):
    # small positive inputs only
    a,b=F(0),F(1)
    require(0<=r<=D)
    if r==0:return a
    for _ in range(24):
        c=(a+b)/2
        if P(c)<r:a=c
        else:b=c
    return b
def exterior(k,n,v):
    # x in [k,k+1] on a negative bounded gap, w=-p(x).
    # If y=P^{-1}(w), it suffices to prove D-x+(n-1)y < Z(w/v).
    # The lower endpoint k=1 needs an estimate vanishing at w=0.
    # Convexity: P(c z)<= c P(z) for c in [0,1] and z>=0.
    # Instead use Z(w/v)=D-1+P^{-1}(w/v) and y<=w, then
    # (n-1)w < P^{-1}(w/v) for sufficiently small w.
    cutoff=F(1,1000)
    while v*P((n-1)*cutoff)>=cutoff:
        cutoff/=2
        require(cutoff>F(1,10**9))
    def visit(a,b,B,depth=0):
        wlo,whi=max(F(0),min(B)),max(B)
        if whi<=cutoff:
            return 1
        Y=inverse_P_upper(whi)
        z=D-a+(n-1)*Y
        if z<=D-1 or v*p(z)<wlo:
            return 1
        require(depth<28,(D,n,v,k,a,b,z,v*p(z),wlo))
        c=(a+b)/2
        L,R=halves(B)
        return visit(a,c,L,depth+1)+visit(c,b,R,depth+1)
    return visit(F(k),F(k+1),bernstein(poly(k,1,True)))

def last_root(k,u):
    # bracket X_k(u) for the actual negative-exterior endpoint
    w=F(1,4) if D==5 else F(1,8)
    a,b=F(k)-w,F(k)+w
    sign=(-1)**k
    require(sign*(p(a)-u)<0<sign*(p(b)-u),(k,u,p(a),p(b)))
    for _ in range(25):
        m=(a+b)/2
        if sign*(p(m)-u)<0:a=m
        else:b=m
    return a,b

def left(L,U,v):
    # Check the sufficient inequalities at s=1, using directed bounds.
    w=v*D
    zlo,zhi=last_root(0,w)
    a1,b1=last_root(1,w)
    a2,b2=last_root(2,w)
    a3,b3=last_root(3,w)
    if D==5:
        L5=(L-6)*zlo-6*(1-a1)
        U5=1-((U-3)*zhi+2*(b2-2)-(1-b1))
        require(L5>0 and U5>0 and U*zhi+2*(b2-2)<2,(L,U,L5,U5))
        require(((L-6)*F(6,5)-6*3)*v*F(137,12)<1)
    else:
        L7=min((L-8+2*r)*zlo-r*(3-a3)-(8-3*r)*(1-a1) for r in range(3))
        require(L7>0,(L,L7))
        require(U*F(11,10)*v*F(363,20)<1)
    return zlo,zhi

rows=[(5,27,27,'0.0056'),(5,28,33,'0.004'),(5,34,48,'0.0013'),(5,49,53,'0.0008'),(5,54,54,'0.000715'),
      (7,56,75,'0.0005'),(7,76,78,'0.0003125'),(7,79,79,'0.0003')]
if __name__=="__main__":
    for D,L,U,vv in rows:
        v=F(vv)
        require(U*v<F(16,100) and (D==5 or U*v<F(4,100)))
        z=left(L,U,v)
        B=bernstein([v*x-y for x,y in zip(poly(D,L),poly(0,-1,True))])
        print("D=%d n=%d..%d v=%s left=PASS"%(D,L,U,v), "H0",checkpoly(B),
              "odd gaps",[exterior(k,U,v) for k in range(1,D,2)],flush=True)
