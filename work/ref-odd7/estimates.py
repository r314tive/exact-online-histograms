"""Rational checks for the D=5,7 direction-coverage arguments."""
from fractions import Fraction as F
from math import comb, factorial, prod

def ck(*args):
    if not all(args):
        raise ArithmeticError(args)
def p(x):
    return prod(F(x)-k for k in range(D))/factorial(D-1)
def pd(x):
    return p(x)*sum(1/(F(x)-k) for k in range(D))
def P(x):
    return -p(-x)
def poly(a,b):
    # sparse ascending coefficients
    out={}
    for i,x in a.items():
        for j,y in b.items():
            out[i+j]=out.get(i+j,0)+x*y
    return out
def add(*args):
    out={}
    for a in args:
        for i,x in a.items():out[i]=out.get(i,0)+x
    return out
def mul(c,a):
    return {i:c*x for i,x in a.items()}
def bern(c):
    n=max(c)
    return [sum(c.get(j,0)*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
def positive(b,depth=0):
    if min(b)>=0:return 1
    ck(depth<=16)
    L,R=[b[0]],[b[-1]]
    while len(b)>1:
        b=[(u+v)/2 for u,v in zip(b,b[1:])]
        L.append(b[0])
        R.append(b[-1])
    return positive(L,depth+1)+positive(R[::-1],depth+1)

def inverse_test(A,B,c,plain=False):
    # x=P(y), W=1+B x, J/W desired lower bound for Y(q x)
    y={1:F(1)}
    x=y
    for j in range(1,D):
        x=poly(x,{0:1,1:F(1,j)})
    W=add({0:F(1)},mul(B,x))
    J=mul(A,add(x,mul(c,poly(x,x))))
    if not plain:
        J=add(J,mul(q,poly(W,y)),mul(-A,y))
        ck(A*(1+c/H)<=q*(1-q))
    # q x W^D - J prod_{j=1..D-1}(W+J/j)
    left=mul(q,x)
    right=J
    for j in range(D):
        left=poly(left,W)
        if j>0:right=poly(right,add(W,mul(F(1,j),J)))
    coeff=add(left,mul(-1,right))
    ck(coeff.get(0,0)==0,plain or coeff.get(1)==0)
    print("  polynomial",A,B,c,"plain" if plain else "with R(T)",positive(bern(coeff)),"Bernstein intervals")
def gap(k):
    lo,hi=F(k),F(k+1)
    for _ in range(26):
        t=(lo+hi)/2
        if sum(1/(t-j) for j in range(D))>0:lo=t
        else:hi=t
    Mlo=abs(p(lo))
    Mhi=prod(max(abs(lo-j),abs(hi-j)) for j in range(D))/factorial(D-1)
    return lo,hi,Mlo,Mhi
for D in (5,7):
    H=sum(F(1,j) for j in range(1,D))
    q,mu,w0,c,scale,bound,N,a,d,d1,MM=map(F,(
        ('.35','.012','.07','.036','1.2','.037','55','.355','.119','.12','.1514') if D==5 else
        ('.2','.0025','.019','.007','1.05','.022','80','.321','.1039','.105','.1332')))
    print("D",D)
    a0,A0,m0,M0=gap(0)
    a1,A1,m1,M1=gap(1)
    aK,AK,mK,M=gap(D//2)
    ck(a0>a,A0<F(36,100),M0<MM,m0>P(d),M0<P(d1),M<D*mu,p(w0)>M,
       1/(1-H*w0)<=scale,H*scale**2*mu<=c,
       mu*p(D+F('.45'))<m0,F('.45')>3*mu*p(D+F('.45')),
       1-(2+2*w0)/D-2*D*mu>0, # also covers initial derivative with 2,2,1
       q*M0<m1,A1+q*M0<F('1.55'),p(D+F('.6'))<D/mu)
    test=F('.6') if D==5 else F('.5')
    ck(test>bound*p(D+test), D*m0/d1>(D-m0)/(1-d1),
       N*MM<bound*p(1+a+(N-1)*d))
    if D==5:
        def f(u):return (1-u*u)*(1+u/2)*(1+u/3)
        ck(p(F('.07'))>M, p(F('.75'))>M,
           F(3,4)*f(3*w0)<1-H*w0,
           F(5,6)*f(F('.12'))<1-H*F('.036'),
           28*F('.036')>1,6*(1-H*w0)>5,
           F(4)/f(F(1,4))>F('3.5'),p(F('2.84'))>F('.028'),f(-F('.16'))>F(4,5))
        inverse_test(F('.18'),F('.55'),c)
        inverse_test(F('.30'),F('.50'),c,True)
        inverse_test(F('.06'),0,0)
        ck(P(F('.60'))<5*q,p(F('10.27'))<1500<p(F('10.3')),p(F('8.7'))<525<p(F('8.77')),
           q*F('4.27')+F('.60')+F('.18')*F('15.7')>F('4.77'),F('.55')*F('15.7')<F('10.5'),M0/4<m1,
           F('.29')*F('5.27')+F('.06')*bound*1500>F('4.77'),
           F('.12')*bound*1500>F('3.77')+F('1.55'), q/pd(F('8.7'))<F('.06')*bound)
    else:
        ck(20*(1-H*w0)>19, F('110.5')**2<2*19**3)
        inverse_test(F('.04'),0,c)
        ck(p(F('11'))<5000,p(F('10'))<1000<p(F('10.2')),
           F('.16')*4+F('.04')*bound*5000>F('3.2')+F('1.55'),q/pd(10)<F('.04')*bound)
    # Bounds for the non-exterior first coordinate in the missed lines.
    vmax,uv,E=(F('.0056'),F('.16'),8) if D==5 else (F('.0005'),F('.04'),25)
    ck(M0<F('.152'),F('.7')+uv*E*F('.152')<1,F('1.05')*uv+D*E*vmax<F('.5'))
    for k in range(D-1):
        a,b,_,_=gap(k)
        ck(k+F('.3')<a<b<k+F('.7'))
    for k in range(D):
        scale=F('1.05') if k==0 else E
        C=comb(D-1,k)
        ck(scale*(1-2*H*scale*vmax*F('.152'))>C)
        if 0<k<D-1:
            ck(prod(1+F('.7')/abs(j-k) for j in range(D) if j!=k)<2*C)
    # Derivative and displacement bounds on the negative exterior.
    if D==5:
        ck(p(F('.875'))>F('.028'),1-2*H*F('1.2')*F('.028')>F(5,6),
           4/(1+F(5,3)*F(1,8))>3)
    else:
        ck(1-2*H*F('1.05')*F('.0035')>F(10,11),
           (1-F(1,64))*(1-F(1,256))*(1-F(1,24))*(1-F(1,32))>F(15,20),
           prod(1-F(1,64*j*j) for j in range(1,4))>F(20,21),
           (1-F(1,64))*prod(1-F(1,8*j) for j in range(2,6))>F(6,8),
           7*(F('1.05')*uv+60*vmax)<1)
    print("  scalar bounds PASS")
