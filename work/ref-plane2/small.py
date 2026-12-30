"""Small upper constructions via direct bivariate algebra, no interpolation."""
from math import comb, prod, factorial, gcd
from fractions import Fraction as Q
from itertools import product
from functools import reduce

class P(dict):
    # Rational bivariate polynomial.
    def __init__(self,x=0):
        super().__init__(x if isinstance(x,dict) else {(0,0):x} if x else {})
    def __add__(self,y):
        z=P(self)
        for k,v in P(y).items():
            z[k]=z.get(k,0)+v
            if not z[k]: del z[k]
        return z
    __radd__=__add__
    def __mul__(self,y):
        z=P()
        for (i,j),a in self.items():
            for (k,l),b in P(y).items():
                ij=(i+k,j+l)
                z[ij]=z.get(ij,0)+a*b
                if not z[ij]:del z[ij]
        return z
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __pow__(self,n):return prod([self]*n,start=P(1))
    def __call__(self,x,y):return sum(a*x**i*y**j for (i,j),a in self.items())
    def dx(self):return P({(i-1,j):a*i for (i,j),a in self.items() if i})
    def dy(self):return P({(i,j-1):a*j for (i,j),a in self.items() if j})

X=P({(1,0):1});Y=P({(0,1):1})
def forms(x,y):
    # in expanded arithmetic from q and L
    q1=5*x*x+2*x*y+y*y-15*x-7*y+10
    q2=x*x+6*x*y+y*y-11*x-7*y+10
    q3=5*x*x+8*x*y+2*y*y-25*x-14*y+20
    return ((y-1)*(x+y-4)*q1,(x-2)*(x+y-4)*q2,(x-2)*(y-1)*q3)
def det(X,Y,Z):
    return sum(X[i]*(Y[i-2]*Z[i-1]-Z[i-2]*Y[i-1]) for i in range(3))
def rank(A):
    pivot={}
    for v in A:
        for i in range(len(v)):
            a=v[i]
            if not a:continue
            if i not in pivot:
                pivot[i]=v
                break
            w=pivot[i]
            v=[x*w[i]-y*a for x,y in zip(v,w)]
            d=gcd(*v) or 1
            v=[x//d for x in v]
    return len(pivot)

def nodecheck(D,N):
    assert len(set(N))==len(N)==comb(D+2,2)-3
    assert min(min(x,y,D+1-x-y) for x,y in N)>=0
    M=[[x**i*y**j for i in range(D+1) for j in range(D+1-i)] for x,y in N]
    assert rank(M)==len(N)
    print(D,len(N),'strict interior and rank OK')
def bern(f,h):
    # Use t=(h+(h+1)s)/(4+4s) and clear the tenth power.
    assert all(i==0 and j<=10 for i,j in f)
    g=sum(c*((h+(h+1)*Y)**j)*((4+4*Y)**(10-j)) for (_,j),c in f.items())
    return min(Q(g.get((0,j),0),4**10*comb(10,j)) for j in range(11))
def disk():
    G=forms(X,Y)
    pt=Q(19,8),Q(11,8)
    dx=[f.dx()(*pt) for f in G]
    dy=[f.dy()(*pt) for f in G]
    val=[f(*pt) for f in G]
    d=det(dx,dy,val)
    assert d==Q(-800415,4194304)
    quad=[(x,y) for x in range(6) for y in range(6-x) if not any(forms(x,y))]
    nodecheck(4,quad)
    print(quad)
    # X is rho, Y is the angular parameter. Clear the common factor (1+t^2)^5.
    U,V,K=1-Y*Y,2*Y,1+Y*Y
    best=[10**50]*4
    for _ in range(4):
        A=19*K+4*U*X
        B=11*K+4*V*X
        # F(A/8K,B/8K) * K^4
        F=[sum(Q(c,8**(i+j))*A**i*B**j*K**(4-i-j) for (i,j),c in f.items()) for f in G]
        h=-K*det(dx,dy,F)*Q(1,d)
        R=(U*det(F,dy,val)+V*det(dx,F,val))*Q(2,d)
        assert not any(i==0 for i,j in R)
        assert all(i<=4 for i,j in R)
        co=[P({(0,j):c for (i,j),c in R.items() if i==k}) for k in range(1,5)]
        assert co[0]==K**5
        # Convert degree-three radial power to Bernstein.
        b=[sum(co[j]*Q(comb(k,j),comb(3,j)) for j in range(k+1)) for k in range(4)]
        tests=[h(1,Y)]+b[1:]
        for j,t in enumerate(tests):
            best[j]=min(best[j],*(bern(t,h) for h in range(4)))
        U,V=-V,U
    print('disk minima',*best)
    assert min(best)>0
def poly(t,D,k=None):
    return prod(t-i for i in range(D) if i!=k)
def grid():
    W={(0,1):-3,(1,3):4,(2,1):3,(2,3):3,(3,4):-12,(4,3):-7,(4,4):12}
    H=sum(w*poly(X,5,u)*poly(Y,5,v) for (u,v),w in W.items())
    assert max(map(sum,H))==5 and len(W)==7
    N=[p for p in product(range(5),repeat=2) if H(*p)==0]
    assert set(N).isdisjoint(W)
    nodecheck(5,N)
    p=poly(X,5)
    assert H(1,3)>0 and H(2,3)<0 and H(2,1)<0
    for l,k,a,b in [(2,2,0,0),(4,1,-12,Q(-9,2)),(4,2,24,0)]:
        assert H(l,k)==0
        assert Q(H.dy()(l,k),p.dx()(k,0))==a
        assert Q(H.dx()(l,k),p.dx()(l,0))==b
        print('endpoint',l,k,a,b)
    for D in (6,8):
        def choose(x,d):
            return Q(poly(x,d),factorial(d))
        def val(x,y):
            return (D-1)*choose(x+y-1,D)-choose(x,D-2)*choose(y,2)-choose(y,D-2)*choose(x,2)
        assert (val(0,0),val(D-2,2),val(D-2,3))==(D-1,-1,D-4)
        nodecheck(D,[p for p in product(range(D),repeat=2) if not val(*p)])
def odd():
    for D in (7,9):
        def p(t):return Q(poly(t,D),factorial(D-1))
        T=-p(Q(-3,2))
        assert T==-(2*D+1)*p(Q(-1,2))
        assert Q(3,2*D-3)<Q(D,T)
        print(D,'T',T,'ratio upper',Q(3,2*D-3),'less than',Q(D,T))
        if D==7:
            def ratio(t,b):return p(7-2*t)-b*p(t)
            assert ratio(0,5)>0>ratio(Q(1,2),5)
            assert ratio(Q(13,4),-9)==Q(2541,262144)>0>ratio(Q(7,2),-9)
assert __debug__
disk()
grid()
odd()
