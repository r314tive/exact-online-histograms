"""Strict rational inequalities for the construction on five lines."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
H=Q(12+34+24+120+31+62,24)
A=Q(57,512)
b=Q(1,128)
assert H<12 and (1-Q(15,8)*16*b)/16>Q(1,32) and Q(1,8)-Q(7,4)*b==A
def basic(e,cap):
    assert H+e*cap<13 and 10*(16+64*e)<200 and 64+H*(16+64*e)<257
    assert 5*(Q(1,4)-24*e)>1
    r=Q(1,100)
    assert Q(1,2)-(Q(17,12)+Q(31,24))*r-r*r-5*(13*e)**2-Q(31,12)*r*13*e-e*cap>Q(2,5)
    assert 13*r<Q(2,5)
def proof():
    e=Q(1,10**9)
    cap=200000
    basic(e,cap)
    assert 24+Q(17,12)*34<73 and 73/(1-73*200*e)<74
    assert 10*74*257<cap
    assert (13*1300+24*1300+cap)*e<Q(1,50)**2<Q(1,12)
    assert Q(2,3)-Q(1,50)>Q(3,5) and 13/Q(3,5)<22
    assert 26/Q(3,5)+13/Q(3,5)**2<80
    assert (2*22*80+24*(80+22)+2*cap)*e<Q(1,1000)<Q(1,12)-Q(2,50)
    assert e*13*Q(3,2)**2*32**3<Q(1,1000) and e*26*Q(3,2)*32**3<Q(2,1000)
    assert Q(101,100)**3/Q(99,100)**2*5/(2*Q(99,100))<4
    print('interpolation, two-zero comparison, positive inverse OK')
    d=Q(1,1000)
    assert (1+Q(1,16))/(A-Q(1,16))<22
    def err(K):return (24*K+K*K)*e/d+e*cap
    assert err(300)<Q(1,10) and 23*Q(121,10)<300
    assert (26+2*300)*e/d*23<Q(15,1000)
    assert (1+Q(17,12)*d+d*d+Q(1,10))/A<10 and 10+Q(121,10)<23
    assert err(23)<Q(13,10000) and 2*(1+d)*Q(13,10000)<Q(3,1000)
    assert min(Q(1,2)*(1-Q(3,2)*d),b-3*d)>Q(3,1000)
    print('normalized edges including switches and both endpoint signs OK')
    z=20*e
    R=e*cap
    assert (Q(17,12)+Q(31,24))*d+d*d+5*z*z+Q(31,12)*d*z+R<Q(3,1000)
    assert (Q(1,2)+Q(17,12)+1)*z*z+(Q(31,24)+Q(31,12))*d*z+R<Q(3,1000)
    assert (Q(1,2)+Q(31,24))*z*z+Q(17,12)*z*d+6*d*d+Q(31,12)*d+R<Q(3,1000)
    assert A-d>Q(11,100) and (Q(503,1000)+d*Q(3,1000))/Q(11,100)<Q(46,10)
    U=26*(1+d)/Q(11,100)+26
    L=(26*(1+d)+Q(3,1000)+Q(46,10))/Q(11,100)+26
    assert U<263 and L<305 and L/(1-U*e)<306
    assert Q(397,1000)>306*d and d*d>10*e and 13+Q(46,10)<20
    assert (1+3*300*e/d)*Q(1,2)<1-3*300*e/d
    print('vertex, weighted joining and chart margins OK')
proof()
