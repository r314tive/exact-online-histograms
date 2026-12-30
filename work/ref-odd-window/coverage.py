"""Exact coverage checks from power-series data, Newton polynomial interpolation,
and fixed rational cuts. No imports from the other reviews."""
from fractions import Fraction as R
from math import comb, factorial, prod

assert __debug__

def set_degree(degree):
    global D,K,C,H
    D=degree
    K=D//2
    C=comb(2*K,K)
    H=sum(R(1,j) for j in range(1,D))

def p(x):
    return prod(R(x)-j for j in range(D))/factorial(D-1)

def P(x):
    return -p(-x)

def slope(x):
    return sum(1/(R(x)-k) for k in range(D))

def pd(x):
    return p(x)*slope(x)

def exp_upper(x):
    assert 0 <= x <= 1
    return sum(x**j/factorial(j) for j in range(8)) + x**8/factorial(8)/(1-x/9)

def positive_on_unit(f,m,order):
    """For deg f <= m evaluate g(t)=(1+t)^m f(t/(1+t)).
    Reconstruct exact coefficients of g by Newton forward differences."""
    def value(i):
        return (i+1)**m * f(R(i,i+1))
    row=[value(i) for i in range(m+1)]
    out=[R(0)]*(m+1)
    # e_k(t) = binomial(t,k).
    basis=[R(1)]
    for k in range(m+1):
        for i,b in enumerate(basis):
            out[i] += b*row[0]
        row=[b-a for a,b in zip(row,row[1:])]
        basis=[(b-k*a)/(k+1) for a,b in zip(basis+[R(0)],[R(0)]+basis)]
    assert sum(c*(m+1)**j for j,c in enumerate(out))==value(m+1)
    assert all(c==0 for c in out[:order]) and out[order]>0 and min(out)>=0
    assert out[-1]==f(R(1))
    return sum(x>0 for x in out)

def interpolation(q,A,B,c,plain=False):
    a,b,c=map(R,(A,B,c))
    def numerator(y):
        x=P(y)
        w=1+b*x
        target=a*(x+c*x*x)/w
        if not plain:
            target += (q-a/w)*y
        return (q*x-P(target))*w**D
    if not plain:
        assert q>a and a*(1+c/H)<=q*(1-q)
    count=positive_on_unit(numerator,2*D*D,1 if plain else 2)
    print('  inverse',a,b,c,'plain' if plain else 'difference',
          'positive coefficients',count,'of',2*D*D+1)

def finite(degree):
    set_degree(degree)
    print('D',D,flush=True)
    mu,z,q,h,cap,scale,a,d,du,m0,N=map(R,
        ('.012','.07','.35','.037','.036','1.2','.355','.119','.12','.1514','55') if D==5 else
        ('.0025','.019','.20','.022','.007','1.05','.321','.1039','.105','.1332','80'))
    # Upper bounds on both maxima by tangents to log |p| at rational points.
    for k,t,u,hi in [(0,a,a+R('.001'),m0),
                     (K,R('2.543') if D==5 else R('3.530'),
                        R('2.545') if D==5 else R('3.532'),D*mu)]:
        assert k<t<u<k+1 and slope(t)>0>slope(u), (k,t,u,slope(t),slope(u))
        assert abs(p(t))*exp_upper((u-t)*slope(t)) < hi
    assert 0<z<a and p(z)>D*mu and H*scale**2*mu<=cap
    assert scale*(1-H*z)>1
    assert (2+2*z)/D + 2*D*mu < 1
    t=p(D+R('.45'))
    assert t*mu<p(a) and t*3*mu<R('.45')
    diff=R('.6') if D==5 else R('.5')
    assert p(D+diff)<D/mu and diff>h*p(D+diff)
    # A1 < 1.48. Anchor feasible and smaller than 1.55.
    assert slope(R('1.48'))<0
    assert q*m0<abs(p(R('1.45'))) and R('1.48')+q*m0<R('1.55')
    assert P(d)<p(a) and P(du)>m0
    assert D*p(a)/du>(D-p(a))/(1-du)
    z0=1+a+(N-1)*d
    assert z0>D and z0-N*d<K and N*m0<h*p(z0)
    print('  all-positive bound at',N,'margin',h*p(z0)-N*m0)
    if D==5:
        assert m0/4 < abs(p(R('1.45')))
        assert p(R('.75'))>D*mu and slope(R('.75'))<0
        # Direct w1 > A z for both cutoffs, using the decreasing branch near 1.
        for r,A in [(z,R(3)),(R('.036'),R(10,3))]:
            assert A*r<R(1,4)
            positive_on_unit(lambda u: p(r*u)-p(1-A*r*u),D,1)
        assert 6*(1-H*z)>5 and 28*R('.036')>1
        positive_on_unit(lambda u:R(u,4)/R('3.5')-p(1-u/4),D,1)
        interpolation(q,'.18','.55',cap)
        interpolation(q,'.30','.50',cap,True)
        interpolation(q,'.06',0,0)
        assert P(R('.60')) < 5*q
        assert p(R('10.27'))<1500<p(R('10.3'))
        assert p(R('8.7'))<q*1500<p(R('8.77'))
        assert q/pd(R('8.7'))<R('.06')*h
        assert R('.29')*R('5.27')+R('.06')*h*1500>R('4.77')
        assert R('.12')*h*1500>R('5.32')
        assert R('.18')*R('15.7')+R('.60')+q*R('4.27') > R('4.77')
        assert R('.55')*R('15.7')<R('10.5')
    else:
        positive_on_unit(lambda u:(1+R('1.3')*u)*u/6-p(1-u),D,2)
        positive_on_unit(lambda u:(1-u*u)*u/20-p(3-u),D,3)
        assert 20*(1-H*z)>19 and 6*H+36*R('1.3')==R('61.5')
        assert 2*19**3>R('110.5')**2
        interpolation(q,'.04',0,cap)
        assert p(11)<5000 and p(10)<q*5000<p(R('10.2'))
        assert R('.04')*140>R('4.75') and R('.16')*4+R('.04')*h*5000>R('4.75')
        assert q/pd(10)<R('.04')*h
    print('  PASS',flush=True)

def high(degree):
    set_degree(degree)
    q=R(1,D)
    mu=R('.34')/(D*C)
    h=R(4,11)/(D*H+1)
    z=R('.35')/C
    T=D/mu
    alpha=q*(1-q)/(2*H)
    # Monotone bases and their first step.
    assert exp_upper(R(1))<R(11,4)
    assert exp_upper(R('.19'))*R('.19')<R(1,4)
    assert exp_upper(R('.45')**2/4)<R('1.06')
    assert H/C < R('.04') and C>=70
    assert H+R(1,D)+R(1,D+1)<R('1.1')*H
    assert comb(D+1,K+1)/R(C)==4*D/R(D+1)>=R('3.6')
    assert (D+2)/R(D)<R('1.25')
    assert comb(2*D+3,D+2)>14*comb(2*D-1,D)
    mid=R(1,2)*prod(1-R(1,4*j*j) for j in range(1,K+1))
    assert mid==C*abs(p(K+R(1,2)))
    assert mid*exp_upper(R(1,4*D*D)) < R('.34')
    assert 1-H*z>R('.98') and z*(1-H*z)>D*mu and z<R(1,2)/H
    assert (2+2*z)/D+D*mu<1
    assert D*mu*R(11,4)<R(1,4)/H and h/mu>20
    assert P(1/H)<1 and slope(R('1.5'))<0
    assert R(3,2)+R(1,4*D)<R('1.53')
    mult=R('.98')*R('.8')/R('1.06')
    assert 2*mult > R('1.4')
    if D==9:
        assert 4+3*mult*C>159
        assert P(R(3,32))<p(R('.3'))
        assert p(16)>160*D/h
        assert p(13)<T and q*T<p(12)
        assert alpha*h*T+4*(q-alpha)>R('4.55')
    else:
        assert H>R(11,4)
        assert R('1.4')*C*R('.19')/H>2*D-2
        assert comb(2*D-1,D)>R('1.4')*C/h
        assert D*comb(2*D-1,D)>q*T
        assert alpha*h*T>D+1
    print('D',D,'h/mu',h/mu,'alpha h T0',alpha*h*T,'PASS')

if __name__=='__main__':
    finite(5)
    finite(7)
    high(9)
    high(11)
    print('PASS all coverage certificate bases')
