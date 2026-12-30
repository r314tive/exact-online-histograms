"""Direct rational computations for Sections 4-7, 10."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
from math import comb,prod,isqrt,gcd,lcm
from itertools import product,combinations
from functools import cache
assert __debug__
def exponents(n,d):
    if n==0:yield ()
    else:
        for i in range(d+1):
            for e in exponents(n-1,d-i):yield (i,)+e
def mon(q,e):
    return prod(t**k for t,k in zip(q,e))
def rank(A):
    # integer row elimination with primitive content reduction
    piv={}
    for row in A:
        s=lcm(*(x.denominator for x in row))
        v=[int(x*s) for x in row]
        for j in range(len(v)):
            if not v[j]:continue
            if j not in piv:
                d=gcd(*v[j:])
                piv[j]=[x//d for x in v]
                break
            w=piv[j]
            a,b=v[j],w[j]
            d=gcd(a,b)
            a,b=a//d,b//d
            v[j:]=[b*x-a*y for x,y in zip(v[j:],w[j:])]
    return len(piv)
def point_rank(P,d):
    E=list(exponents(len(P[0]),d))
    return rank([mon(q,e) for e in E]for q in P)
def check4():
    for alpha in (1,2):
        def h(x,y,z):
            return x*y*(y+1)+y*z*(z+1)+z*x*(x+1)+(1+alpha)*x*y*z
        P=[p for p in product((-1,0,alpha), repeat=3) if h(*p)==0]
        assert len(P)==point_rank(P,3)==16
        assert h(-1,alpha,alpha)==-alpha*(1+alpha)
        assert h(0,alpha,alpha)==alpha**2*(1+alpha)
        t=(2,Q(9,4))[alpha-1]
        assert t*(1+t)*(t-alpha)==(6,Q(117,64))[alpha-1]
        if alpha==1:
            # All 9 coefficient rows, ascending powers of z.
            tab=[[0,0,-2,2],[0,-2,0,2],[2,4,4,2],
                 [0,0,1,1],[0,-1,0,1],[0,0,1,1],
                 [0,4,4,0],[0,4,0,0],[-2,0,-2,0]]
            for (x,y),expected in zip(product((-1,0,1),repeat=2),tab):
                J=[-x*y*(y+1),y*y-1+3*x-2*x*y-3*x*y*y+2*x*x,y*y-3*x*y,1-x]
                assert J==expected
                for z in (-1,0,1):
                    assert ((x,y,z)in P)==(not sum(c*z**i for i,c in enumerate(J)))
    print('Signed grids, ranks 16 and all z-fiber coefficients agree.')
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def newton(d,roots,J):
    # Truncated product of the differences from the definition, no modular reduction.
    coeff=[1]+[0]*d
    for R,j in zip(roots,J):
        D=[1]
        c=Q(1)
        for k in range(1,len(R)):
            after=c*(1-Q(R[j],R[k]))
            D.append(after-c)
            c=after
        coeff=[sum(D[j]*coeff[k-j] for j in range(min(k+1,len(D)))) for k in range(d+1)]
    return sum(coeff)
def sample(n,d,family):
    p=100*d*d+1
    while not prime(p):p+=1
    e=Q(1,p)
    def root(m):return tuple(r-j*e for j,r in enumerate(m))
    if family=='high':
        R=[root([-j*p for j in range(d-2)]+[5,3])]*n
        gap=[(d-1,d-2)]*n
    if family=='fourth':
        R=[root((0,5,3,-5))]*n
        gap=[(2,1)]*n
    if family=='third':
        R=[root((0,2,-9))]*4+[root((0,5,9))]*(n-4)
        gap=[(0,1)]*4+[(1,2)]*(n-4)
    if family=='mixed':
        R=[root((0,13,14,20,25))]+[root((0,27,26,20,15))]*(n-1)
        gap=[(2,3)]*n
    assert p>n*(d-1)
    if d**n < 800:
        for J in product(range(d),repeat=n):
            h=newton(d,R,J)
            assert (h==0)==(1<=sum(J)<=d)
    for i,(l,r) in enumerate(gap):
        fixed=[j for j in range(n)if j!=i]
        J=[0]*n
        if family=='high':
            J[fixed[0]]=3 if d>=6 else 1
            if d==5:J[fixed[1]]=2
        if family=='fourth':J[fixed[0]]=J[fixed[1]]=3
        if family=='third':J[:4]=[2]*4
        if family=='mixed':J[0 if i else 1]=4
        u,v=sorted([R[i][l],R[i][r]])
        assert not any(u<x<v for x in R[i])
        J[i]=l
        a=newton(d,R,J)
        J[i]=r
        b=newton(d,R,J)
        assert a*b<0
        if family=='mixed':
            Y=R[0 if i else 1]
            A,B=R[i][l],R[i][r]
            C,V=Y[4],Y[3]
            ratio=(1-B/R[i][1])/(1-A/R[i][1])*(1-B*C/(A*V))/(1-C/V)
            assert b==ratio*a
            assert max(R[i][2:4])*(v-u)**2*(R[i][1]-R[i][4])**2/16<8500
            assert min(abs(prod(x-y for y in R[i])) for x in (4,17 if i else 23))>8500
        if family=='fourth':
            assert Q(1,4)<b<Q(2,3) and a<0
            assert (v-u)**2*v*(v-R[i][3])/4<51
            assert min(abs(prod(x-y for y in R[i])) for x in (Q(3,2),Q(-5,2)))>51
        if family=='high':
            K=p+e
            scale=prod(j*K for j in range(1,d-2))
            assert 5*(2+e)**2*(1+5/K)**(d-3)/4<6
            assert prod(Q(3,2)-y for y in R[i])/scale>7
            for k in range(1,min(3,d-3)+1):
                for sign in (-1,1):
                    assert abs(prod(-k*K+sign-y for y in R[i]))/scale>6
    print('Newton signs',family,n,d,p,'axes',len(R),'complete grid checked',d**n<800)
def short_planar():
    X=(-4,0,1,3,4)
    Y=(-5,-4,-1,0,1)
    weights={(0,-4):-1,(1,-4):-12,(4,0):-3,(4,1):-2,(0,-5):6,(1,-5):2,(3,-1):10}
    assert point_rank(list(weights),2)==6
    for m in exponents(2,2):assert not sum(w*mon(p,m) for p,w in weights.items())
    P=[p for p in product(X,Y) if p not in weights]
    assert point_rank(P,5)==len(P)==18
    hv={(x,y):w*prod(x-a for a in X if a!=x)*prod(y-b for b in Y if b!=y)for (x,y),w in weights.items()}
    assert hv[0,-4]*hv[1,-4]<0 and hv[4,0]*hv[4,1]<0
    vals=[abs(prod(t-s for s in R)) for t,R in ((Q(7,2),X),(Q(-9,2),Y),(Q(-5,2),Y))]
    assert vals==[Q(n,32) for n in (525,693,1575)]
    print('Integer quintic ranks, signs, values',vals)
    a=Q(1,2)-Q(1,4096)
    def f(x,b):return x*(x-b)*(x-1)*(x-2)
    def H(x,y,b):
        q=(b-1)*((x-b)*(x-1)+(y-b)*(y-1))+b*(x-1)*(y-1)
        return f(x,b)+f(y,b)+(x-2)*(y-2)*q
    R=(a,2,1,0)
    P=[(x,y) for x,y in product(R,repeat=2) if H(x,y,a)==0]
    assert len(P)==point_rank(P,4)==12
    assert {q:H(*q,a)for q in product(R,repeat=2) if q not in P}=={
        (a,a):a*(a-1)**2*(a-2)**2,(0,0):4*a*(2*a-1),(1,0):2*a*(a-1),(0,1):2*a*(a-1)}
    for x,y in product(map(Q,range(5)),repeat=2):
        assert H(x,y,Q(1,2))==x*x+x*y+y*y-Q(5,2)*(x**3+y**3)+x*y*(x+y)/4+x**4+y**4-x*y*(x*x+y*y)/2+x*x*y*y/2
        diff=(x-2)*(y-2)*(x*x+y*y+x*y-(a+Q(3,2))*(x+y)+2*a)-x*(x-1)*(x-2)-y*(y-1)*(y-2)
        assert 4096*(H(x,y,Q(1,2))-H(x,y,a))==diff
    r=Q(1,8)
    assert 4*r**3+7*r-2*a<0
    assert (2+r)**2*(3*r*r+4*r+1)+2*r*(1+r)*(2+r)<8
    assert (Q(1,2)-11*r/4)*r*r==Q(5,2048)>Q(8,4096)
    c=Q(8,5)
    def U(t):return t*(1-t)*(2-t)
    def h(x,y):return (200*x+5*y)*U(x)+(770*y-48*x)*U(y)-(1-x)*(2-x)*(1-y)*(2-y)
    for y in range(5):assert 25*h(c,y)==2*(5*y+1)*(7*y-5)*(11*y-6)*(25*y-51)
    P=[q for q in product(range(3),repeat=2) if any(q)]+[(c,y)for y in (Q(-1,5),Q(5,7),Q(6,11),Q(51,25))]
    assert all(not h(*q) for q in P)
    assert point_rank(P,4)==12
    assert Q(1,16)*(Q(21*200,16)-Q(45*(5+48),32))-Q(45,16)**2==Q(1965,512)
    print('Both planar quartics pass exact degree-bounded identity tests and rank checks.')
def cycle():
    edges=[(i,(i+1)%5)for i in range(5)]
    def h(x):
        s=sum(x)
        return (s-1)*(s-2)-sum(x[i]*x[j] for i,j in edges)
    for n in range(5,11):
        P=[x for x in product(range(2),repeat=n) if not h(x)]
        assert len(P)==point_rank(P,2)==n*(n+1)//2
        # The subtraction identity is quadratic, so test on a full Newton set.
        for i,j in edges:
            for k in range(n):
                if k in ((i-1)%5,i,j,(j+1)%5):continue
                t=tuple(int(u in (i,j,k))for u in range(n))
                assert h(t)==1
            for r in exponents(n,2):
                o=[Q(1-z,2)for z in r]
                P=o[:]
                P[i]+=r[i]
                P[j]+=r[j]
                d=r[i]+r[j]
                assert h(P)-h(o)==d*(2*sum(o)+d-4)+Q(r[i]*r[(i-1)%5]+r[j]*r[(j+1)%5],2)
    print('Five-cycle ranks, initial signs and subtraction identity verified for n=5..10.')
def products(P,D,V,limit,expected):
    assert point_rank(P,D)==len(P)==comb(D+2,2)-3 and len(V)==3
    assert all(not f(x,y) for f in V for x,y in P)
    delta=[]
    for d in range(D,limit+1):
        # The integer simplex is unisolvent in degree d.
        test=list(exponents(2,d))
        rankprod=rank([f(x,y)*x**i*y**j for x,y in test] for f in V for i,j in exponents(2,d-D))
        delta.append(len(test)-len(P)-rankprod)
    assert delta==expected
    print('Exact product defects from',D,'through',limit,delta)
def check10():
    U=lambda x,y:y*(y-1)*(y-2)*(y-3)
    B=lambda x,y:(x-3)*(y-1)*(y-2)*(y-3)
    for c in (lambda y:0,lambda y:3*y-2):
        A=lambda x,y:(x-1)*(x-2)*(x-3)*(x-c(y))
        P=[(x,y)for y in (2,3)for x in (1,2,3,c(y))]+[(1,1),(2,1),(3,1),(3,0)]
        products(P,4,[U,B,A],9,[0]+[1]*5)
    P=[(-1,y) for y in range(5)]+[(x,y) for x,y in product(range(3),repeat=2) if 1<=x+y<=3]
    V=[lambda x,y:(x+1)*x*(x-1)*(x-2),lambda x,y:(x+1)*y*(y-1)*(y-2),lambda x,y:(x+1)*(x+y-1)*(x+y-2)*(x+y-3)]
    products(P,4,V,9,list(range(6)))
    C=lambda x:(x-1)*(x-2)*(x-3)
    G=C
    T=lambda y:G(y-3)
    h=lambda y:Q(45*y*(7-y)-442,32)
    A=lambda x,y:(x-1)*(x-2)*((x-Q(10,3))*(x-Q(11,3))*((x-5)**2-h(y))-Q(5*G(y),144))
    P=[(x,y)for y in (1,2,3)for x in (1,2,Q(10,3),Q(11,3))]
    P+= [(5+s*r,y) for y,r in ((2,Q(1,2)),(3,Q(7,4))) for s in (-1,1)]
    P+=list(product((1,2,3),(4,5,6)))
    assert [h(j)for j in range(1,4)]==[Q(-43,8),Q(1,4),Q(49,16)]
    assert all(4-h(j)==Q(5*G(j),32) for j in (4,5,6))
    products(P,6,[A,lambda x,y:C(x)*G(y),lambda x,y:G(y)*T(y)],12,[0]+[2]*6)
    for n in range(2,18):
        for d in range(2,21):
            if n+d<6:continue
            c=[1]
            for i in range(n):
                c=[sum(c[max(0,j-d+1):j+1])for j in range(len(c)+d-1)]
            s=n*(d-1)
            assert sum(c)==d**n and c==c[::-1]
            m=comb(n+d,n)-n-1
            vals=[sum(c[L-d+1:L+1])-m for L in range(d,s)]
            assert vals[0]==vals[-1]==0 and all(x>0 for x in vals[1:-1])
    print('Threshold endpoints and positivity agree through n=17,D=20.')
if __name__=='__main__':
    check4()
    for n,d,k in [(4,3,'third'),(5,3,'third'),(6,3,'third'),(3,4,'fourth'),(4,4,'fourth'),(2,5,'mixed'),(3,5,'mixed'),(3,5,'high'),(4,5,'high')]+[(2,d,'high')for d in (6,7,8,9,10,19,30,51)]:sample(n,d,k)
    short_planar()
    cycle()
    check10()
