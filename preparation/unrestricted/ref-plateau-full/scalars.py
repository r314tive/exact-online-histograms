"""Exact scalar checks for Sections 1--10. No project imports, no floats.
Line numbers refer to a preprint draft before copyediting. Bounds are endpoint
certificates after the monotonicity arguments in REPORT.ru.md.
"""
import os,sys
from fractions import Fraction as Q
from functools import total_ordering
from math import isqrt
assert __debug__
print(sys.version,sys.platform,__import__('platform').machine(),(os.nice(0) if hasattr(os,'nice') else 'n/a'))
@total_ordering
class Rad:
    def __init__(self,a,b=0):
        self.a,self.b=Q(a),Q(b)
    def __add__(x,y):
        if not isinstance(y,Rad):y=Rad(y)
        return Rad(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return Rad(-x.a,-x.b)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if not isinstance(y,Rad):y=Rad(y)
        return Rad(x.a*y.a+rad*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        if not isinstance(y,Rad):y=Rad(y)
        d=y.a*y.a-rad*y.b*y.b
        return x*Rad(y.a/d,-y.b/d)
    def __rtruediv__(x,y):return Rad(y)/x
    def __eq__(x,y):return not (x-y).a and not (x-y).b
    def __lt__(x,y):
        w=x-y
        if w.b==0:return w.a<0
        if w.a==0:return w.b<0
        if w.a*w.b>0:return w.a<0
        return (w.a<0)==(w.a*w.a>rad*w.b*w.b)
    def __repr__(x):return f'({x.a} + ({x.b}) sqrt({rad}))'
def cap(d):return 3/(150-4*d)
def F(D):return D*(3+10*(D-10)/(D-4))
def arc(D):return D*(7*D-64)/(D-4)
def display(vals,printed):
    for x,s in zip(vals,printed.split(),strict=True):
        margin=Q(1,2*10**len(s.split('.')[1]))
        assert Q(s)-margin<x<Q(s)+margin,(x,s)
    print('PASS rounded',printed)
for rad in (916369,901):
    assert isqrt(rad)**2!=rad
    y=Rad(0,1)
    if rad==916369:
        D=(1175+y)/208
        d=(8531-2*y)/520
        assert Q(41,4)<D<Q(1031,100) and F(D)==Q(279,8)
        assert Q(1271,100)<d<13 and 8*(4*D+5*d)==837
        display((d,cap(d),2/D),'12.723955 0.0302712 0.1950971')
    else:
        D=(74+2*y)/13
        d=(1108-8*y)/65
        p=17*D/12
        e=Q(119,6)
        delta=4*(D-10)/(D-4)
        assert Q(10310255,10**6)<D<Q(10311,1000)
        assert 13*D*D-148*D+144==0 and F(D)==36
        assert 2/D==(37-y)/36 and 4*D+5*d==108 and d==D*(1+3*delta/2)
        assert 13<d<Q(705,52)<Q(1037,72)<p<e<Q(75,2)
        assert Q(17,6)/d>Q(1,5) and Q(17,6)/p==2/D
        assert Q(17,6)/e==Q(1,7) and cap(e)==Q(9,212)<Q(1,7)
        assert 2*p/D-2==Q(5,6)
        display((d,cap(d),2/D),'13.351795 0.0310582 0.1939816')
        display((p,cap(p),2/D),'14.606196 0.0327600 0.1939816')
        display((e,cap(e),Q(1,7)),'19.833333 0.0424528 0.1428571')
    assert arc(D)==d and 14*D-d-64>0 and (14*D-d-64)*(14*D-d-64)==d*d+16*d+4096
    assert 0<2*d/D-2<Q(5,8)
lo=Q(1031,100)
eps=Q(5,6)
print('Off-centre A-2 upper',24/lo+eps-3)
assert 24/lo+eps-3<Q(1,6)
assert Q(103,10)*5-12+Q(23,4)==Q(181,4)
assert 58-Q(181,4)==Q(51,4)<Q(64,5)==Q(103,10)+Q(5,2)
assert 5*lo/4>Q(51,4)
assert 5*Q(103,10)-12-3-2*Q(87,8)==Q(59,4)
assert 27-Q(59,4)==Q(49,4)<15-eps
assert 1+2*eps==Q(8,3) and Q(5,2)*Q(8,3)<8 and 18-4*Q(8,3)>7
A=Q(2)
g=Q(159,8)-lo*(1+A-eps)/2
g0=12-5*lo/6
gp=Q(159,4)-lo*(3+A)/2
mp=18-1-Q(8,3)
assert g<9 and g0<Q(7,2) and max(g+g0,gp)<14<mp
assert 4-lo/2<0 and g+4*A<17
print('High test g,g0,max pair,minimum total, gap',g,g0,gp,mp,mp-gp)
m=Q(233,8)+Q(7,3)*lo-Q(19,6)-50
assert m>0 and Q(233,8)+Q(7,3)*Q(577,56)-Q(19,6)==50
print('Rule R minimum margin',m)
assert eps+Q(1,3)==Q(7,6)
for D in (Q(103,10),Q(14)):
    z=Q(17,12)-Q(15,2)/D
    assert z>0 and 33*z>17*D/12+Q(15,2)
assert 7*eps<6
assert (6-eps)/33>Q(5,32)
assert Q(11,6)*lo-12>Q(34,5)
assert Q(5,32)*(Q(24,5)*Q(11,10)-4)==Q(1,5)
assert Q(5,32)*(Q(11,10)*(2*Q(103,10)-12)-4)==Q(273,320)>eps
assert 1-Q(5,32)*Q(11,10)*Q(103,20)==Q(147,1280)>0
assert lo-Q(5,3)*(12-Q(5,6)*lo)>Q(35,9)
assert (lo-4)*(3*lo/8-Q(17,6))>6 and 2*lo*(lo-4)>120 and 5*lo/2>25
low=Q(41,4)
assert 12-5*low/6<Q(7,2) and low-Q(7,2)>6
assert 3*low-8>(low+7)/2
assert Q(279,8)-25-Q(47,8)==4 and (Q(279,8)+82-108)/2==Q(71,16)
assert arc(low)==Q(1271,100)
z=Q(10253,1000)
assert arc(z)==Q(79676063,6253000) and 2*arc(z)/z-2==Q(3036,6253)
assert 8*(4*z+5*arc(z))-837==Q(608226,781625)
# Section 10. Only rational bounds and one radical at a time.
rad=65521
H=(161+Rad(0,1))/44
assert 9<H<10 and 2/H<Q(5,22) and 66/(5*H)<Q(22,15) and 2/H-Q(5,33)<Q(7,38)
assert 59401*11**2+103706*11-7884675>0
assert arc(Q(10))<11 and arc(Q(61,6))<Q(25,2)
assert Q(5,1)/(Q(25,2)+12)>Q(1,5)
assert Q(12,61)<Q(1,5) and Q(1,5)/Q(1,7)<Q(22,15)
for d in (Q(5),Q(17,3),Q(85,11),Q(25,3),Q(12)):
    g=(Q(11,6)/(d-2) if d<=Q(17,3) else Q(17,6)/d if d<=Q(85,11)
       else 1/(d-5) if d<=Q(25,3) else Q(5,2)/d)
    assert g>=Q(5,2)/d
d=Q(19,4)
u=Q(15,2)/d-1
v=9/d-Q(3,2)
assert u==17/d-3==Q(11,19) and v==Q(15,38)
assert u-v==Q(7,38) and u/v==Q(22,15) and cap(d)==Q(3,131)
for c,mx,ratio,bnd,gap in [(Q(2),Q(19,90),Q(55,36),Q(17,12),Q(5,34)),
                           (Q(5,3),Q(5,18),Q(11,6),Q(17,10),Q(7,34))]:
    assert Q(11,18)-c/5==mx and Q(11,18)/(c/5)==ratio
    assert Q(17,6)/c==bnd<ratio and (Q(17,6)-c)/Q(17,3)==gap<mx
rad=22
Z=3+3*Rad(0,1)/2
assert 13<Q(133,10)<(97-15*Rad(0,1))/2<Q(161,12)<17*Z/12<Q(1037,72)
display((61/(6*Z),),'1.0131')
print('PASS exact arithmetic endpoints, conditional rank range, width comparisons')
