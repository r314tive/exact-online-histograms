"""Independent finite checks for the strict grids and the triangular quintic variant.

Uses only the Python standard library.
No task inputs read. Formulae are entered explicitly for independent tests.
"""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr, product
from math import comb, prod, isqrt, factorial
from collections import Counter
import platform, sys

def prime(z):
    return z>1 and all(z%d for d in range(2,isqrt(z)+1))
def denominator(n,D):
    p=max(100*D*D,n*(D-1))+1
    while not prime(p): p+=1
    return p
def grid(n,D,five=False):
    p=denominator(n,D)
    e=Q(1,p)
    def row(*m):return tuple(t-i*e for i,t in enumerate(m))
    if D==3:
        assert n>=4
        return [(4,row(0,2,-9))]+([(n-4,row(0,5,9))] if n>4 else [])
    if D==4:
        assert n>=3
        return [(n,row(0,5,3,-5))]
    if D==5 and five:
        return [(1,row(0,13,14,20,25)),(n-1,row(0,27,26,20,15))]
    assert D>=6 or n>=3
    return [(n,row(*[-p*i for i in range(D-2)],5,3))]
def multiplicity(J):
    return factorial(len(J))//prod(factorial(i) for i in Counter(J).values())
def convolution(P,R,D):
    S=[0]*(min(D,len(P)+len(R)-2)+1)
    for i,c in enumerate(P):
        for j in range(min(len(R),D+1-i)):
            S[i+j]+=c*R[j]
    return S
def scaled_rows(X,p):
    # common denominator B, via exact fractions. Production formula d_k from
    # telescoping differences, independent of coefficient endpoint identities.
    R={}
    B=prod(abs(int(p*x)) for x in X[1:])
    for j,x in enumerate(X):
        row=[B]
        v=Q(B)
        for k,r in enumerate(X[1:],start=1):
            u=v*(1-x/r)
            d=u-v
            assert d.denominator==1
            assert (d.numerator-B*(-1)**k*comb(j,k))%p==0
            row.append(int(d))
            v=u
        assert sum(row)==int(j==0)*B
        R[j]=row
    return R,B
def vertices(n,D,five=False):
    p=denominator(n,D)
    axes=grid(n,D,five)
    parts=[]
    parentden=1
    for m,X in axes:
        R,B=scaled_rows(X,p)
        parentden*=B**m
        classes=[]
        for J in cwr(range(D),m):
            v=[1]
            for j in J:
                v=convolution(v,R[j],D)
            classes.append((sum(J),multiplicity(J),v))
        parts.append(classes)
    total=hits=checked=0
    for C in product(*parts):
        t=sum(c[0] for c in C)
        mult=prod(c[1] for c in C)
        v=[1]
        for c in C: v=convolution(v,c[2],D)
        val=sum(v)
        assert bool(val)==(t==0 or t>D)
        if not t: assert val==parentden
        if t>D: assert (val-parentden*(-1)**D*comb(t-1,D))%p==0
        total+=mult
        hits+=int(val==0)*mult
        checked+=1
    assert total==D**n and hits==comb(n+D,n)-n-1
    return total,checked
def g(X,t):return prod(t-r for r in X)
def vertexvalue(XJ,D):
    v=[1]
    for X,j in XJ:
        x=X[j]
        C=Q(1)
        F=[1]
        for k in range(1,j+1):
            d=-C*x/X[k]
            C+=d
            F.append(d)
        v=convolution(v,F,D)
    return sum(v)
def edges(n,D,five=False):
    axes=grid(n,D,five)
    p=denominator(n,D)
    e=Q(1,p)
    allcases=[]
    if D==3:
        T=axes[0][1]
        assert list(sorted(T))==[T[2],0,T[1]] and -T[2]>T[1]
        t=1-T[2]/T[1]
        assert Q(11,2)<t<Q(551,100)
        allcases.append((T,(0,1),[(T,2)]*3,[t*(t*t-6*t+3),(t-1)*(t*t-8*t+1)]))
        if n>4:
            U=axes[1][1]
            u=1-U[2]/U[1]
            L=4*(t-1)*(t*t-5*t+1)
            assert u<-Q(3,4) and 0<U[2]-U[1]<U[1]
            assert 0<L<69 and 6*t*t-16*t+6>99
            allcases.append((U,(1,2),[(T,2)]*4,[L,L+u*(6*t*t-16*t+6)]))
    elif D==4:
        X=axes[0][1]
        _,B,A,C=X
        t=1-A/B; u=1-C/B; v=u*(1-C/A)
        L=v*v-4*u*v+2*v+u*u
        R=L+t*(2*u*v-2*u*u-4*v+2*u)
        assert Q(1,4)<L<Q(2,3) and R<0
        assert (B-A)**2*B*(B-C)/4<51<min(abs(g(X,Q(-5,2))),abs(g(X,Q(3,2))))
        allcases.append((X,(1,2),[(X,3)]*2,[L,R]))
    elif D==5 and five:
        X,Y=(X for m,X in axes)
        for U,V,t in [(X,Y,23),(Y,X,17)]:
            _,c,A,B,H=U
            C=V[4]
            assert min(A,B)<C<max(A,B) and (A-c)*(B-c)>0
            assert max(A,B)*(A-B)**2*(c-H)**2/16<8500<min(abs(g(U,4)),abs(g(U,t)))
            assert min(H,B)<t<max(H,B) and 4<min(U[1:])
            ratio=(c-B)/(c-A)*B/A*(A-C)/(B-C)
            assert ratio<0
            first=vertexvalue([(U,2),(V,4)],D)
            allcases.append((U,(2,3),[(V,4)],[first,first*ratio]))
    else:
        X=axes[0][1]
        m=D-3
        K=p+e
        A,B=X[-2:]
        a=prod(1-A/x for x in X[1:-2])
        b=prod(1-B/x for x in X[1:-2])
        assert A>B>2 and B/A<Q(3,5)
        R0=(1+5/K)**m
        assert 5*(2+e)**2*R0/4<6
        def normalized(t):return abs(g(X,t))/(K**m*factorial(m))
        assert normalized(Q(3,2))>7
        for i in range(1,min(3,m)+1):
            for d in (-1,1):
                val=normalized(-i*K+d)
                assert val>K*K/(16*D**3)>6
        J=[3] if D>=6 else [1,2]
        allcases.append((X,(D-2,D-1),[(X,j) for j in J],[-a,b*(2-3*B/A)]))
    for U,JK,fixed,goal in allcases:
        assert len(fixed)<n
        x,y=sorted([U[i] for i in JK])
        assert not any(x<t<y for t in U)
        V=[vertexvalue([(U,j)]+fixed,D) for j in JK]
        assert V==goal and V[0]*V[1]<0
    return len(allcases)
def modrank(A,p=1000003):
    assert prime(p)
    R=[]
    for row in A:
        R.append([x.numerator*pow(x.denominator,-1,p)%p for x in row])
    i=0
    for j in range(len(R[0])):
        k=next((k for k in range(i,len(R)) if R[k][j]),None)
        if k is None:continue
        R[i],R[k]=R[k],R[i]
        inv=pow(R[i][j],-1,p)
        for k in range(i+1,len(R)):
            b=R[k][j]*inv%p
            R[k]=[(x-b*y)%p for x,y in zip(R[k],R[i])] if b else R[k]
        i+=1
        if i==len(R): break
    return i
def ranks(G,X,n,D,tag):
    T=[x for x in G if x not in X]
    N=comb(n+D,n)-n-1
    s=n*(D-1)
    assert len(X)==N and len(X)+len(T)==D**n
    alpha=sorted(product(range(D),repeat=n),key=sum)
    def ev(k,pts):
        return [[prod(t**j for t,j in zip(x,a)) for a in alpha if sum(a)<=k] for x in pts]
    assert modrank(ev(D,X))==N
    p=1000003
    assert all(len({x[i].numerator*pow(x[i].denominator,-1,p)%p for x in G})==D for i in range(n))
    defects=[]
    for L in range(D,s+1):
        H=sum(sum(a)<=L for a in alpha)
        J=sum(sum(a)<=L-D for a in alpha)
        rank=modrank(ev(L-D,T))
        assert rank==min(J,len(T))
        defects.append(H-N-rank)
    assert defects[0]==defects[-1]==defects[-2]==0
    print(tag,"rank",N,"grid complement ranks verify defects L=D..s",defects)
def planar5():
    X=(-4,0,1,3,4);Y=(-5,-4,-1,0,1)
    T=[(0,-4,-1),(1,-4,-12),(4,0,-3),(4,1,-2),(0,-5,6),(1,-5,2),(3,-1,10)]
    A=[[x**i*y**j for i in range(3) for j in range(3-i)] for x,y,w in T]
    assert modrank(A)==6
    assert all(sum(w*x**i*y**j for x,y,w in T)==0 for i in range(3) for j in range(3-i))
    def factors(Z,u):
        L=[1]
        for z in Z:
            if z!=u: L=convolution(L,[-z,1],8)
        return L
    H=[[sum(w*factors(X,x)[i]*factors(Y,y)[j] for x,y,w in T) for j in range(5)] for i in range(5)]
    assert all(H[i][j]==0 for i,j in product(range(5),repeat=2) if i+j>5)
    def h(x,y):
        return sum(H[i][j]*x**i*y**j for i,j in product(range(5),repeat=2))
    G=list(product(X,Y))
    pts=[(x,y) for x,y in G if not h(x,y)]
    assert set(G)-set(pts)=={(x,y) for x,y,w in T}
    signs=[h(0,-4),h(1,-4),h(4,0),h(4,1)]
    assert signs[0]*signs[1]<0 and signs[2]*signs[3]<0
    assert [abs(g(Z,Q(k,2))) for Z,k in [(X,7),(Y,-9),(Y,-5)]]==[Q(525,32),Q(693,32),Q(1575,32)]
    print("original quintic signs",signs)
    ranks(G,pts,2,5,"original planar quintic")
def cubic():
    def h(x,y,z):
        return x*y*(1+y)+y*z*(1+z)+z*x*(1+x)+3*x*y*z
    G=list(product((-1,0,2),repeat=3))
    pts=[u for u in G if not h(*u)]
    assert [h(x,2,2) for x in (-1,0)]==[-6,12]
    assert Counter(sum(x!=0 for x in t) for t in pts)=={0:1,1:6,2:6,3:3}
    ranks(G,pts,3,3,"cyclic cubic")
def triangular_rank(n,D,five=False):
    axes=[X for m,X in grid(n,D,five) for _ in range(m)]
    G=list(product(*axes))
    X=[x for x in G if 1<=sum(axis.index(t) for axis,t in zip(axes,x))<=D]
    ranks(G,X,n,D,f"triangular n={n} D={D}")
if __name__=="__main__":
    print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0])
    cubic();planar5()
    for n,D,f in [(4,3,False),(5,3,False),(3,4,False),(2,5,True),(3,5,False),(3,5,True),(2,6,False)]:
        triangular_rank(n,D,f)
    cases=tot=reps=0
    for D in range(3,12):
        for n in range(2,8):
            if n==2 and D<5 or n==3 and D==3:continue
            for five in ([True,False] if D==5 and n>=3 else [D==5]):
                N,k=vertices(n,D,five)
                cases+=1;tot+=N;reps+=k
    print("triangular grid checks",cases,"multiset classes",reps,"ordered tuples covered",tot)
    cases=nedges=0
    for D in list(range(3,82))+[100,128,200]:
        for n in (2,3,4,7,10**6):
            if n==2 and D<5 or n==3 and D==3:continue
            for five in ([True,False] if D==5 and n>=3 else [D==5]):
                nedges+=edges(n,D,five);cases+=1
    print("analytical endpoint formula and strict gap checks",cases,"cases",nedges,"edges, up to D=200, n=10^6")
    print("all assertions passed")
