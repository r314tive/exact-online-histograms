"""Directed rational checks for constants in the asymptotic and all-D arguments."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import isqrt
import os,sys,platform,time
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
print(platform.platform(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
def root(x):
    k=10**22
    a=Q(isqrt(int(x*k*k)),k)
    b=a+Q(1,k)
    assert a*a<=x<b*b
    return a,b
def atan(x):
    assert 0<x<1
    s=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(90))
    return s,s+x**181/181
a,b=atan(Q(1,5));c,d=atan(Q(1,239))
plo,phi=16*a-4*d,16*b-4*c
assert Q('3.14159')<plo<phi<Q('3.14160')
sq2lo,sq2hi=root(Q(2))
lo,hi=atan(1/sq2hi)[0],atan(1/sq2lo)[1]
assert Q('.615')<lo<hi<Q('.616')
assert Q('.955')<plo/2-hi<phi/2-lo<Q('.956')
assert Q('.353')<1/(2*sq2hi)<1/(2*sq2lo)<Q('.354')
assert Q('.353')/Q('.616')-Q('.5')/Q('.615')**2>-Q('.76')
assert Q('.353')/Q('.956')+Q('.5')/Q('.956')**2>Q('.91')
assert Q('.91')*(1-Q(1,28))**2-Q('.76')>Q(1,28**2)
assert (1-Q('0.05')**2/6)**(-2)<Q('1.01')
assert 4/phi*(1-(phi/(4*28))**2/2)>Q('1.25')
assert 4/plo<Q('1.28')
assert 1/Q('1.7')+1/(2*root(Q('1.7')*(1-Q('1.7')/28**2))[0])<1
assert Q('136.5')*(Q('.25')-Q(2,28**2))>Q('18.72')+12*Q('2.56')/28
assert Q('1.25')*(1-Q(1,28))**2-Q('.402')/28>1+Q(1,28**2)
assert 12*Q(15,2)*Q('1.25')/Q('282.5')>12*(Q('.402')+Q('2.56')/Q('57.5'))/28+6*290/Q('281.5')/28**2
print('PASS elementary constants D>=28')
a,b=root(Q(5))
tl=plo/4+atan((a-2)/(a+2))[0]
th=phi/4+atan((b-2)/(b+2))[1]
x,y=root(Q(2,5))
ll=2*(lo-y*th)/phi
lh=2*(hi-x*tl)/plo
assert Q('.0531839639069')<ll<lh<Q('.0531839639070')
C=Q(60);L=Q(115,2)
u,v=root(C*(C+12))
q,r=root(L*(L+12))
clo=(12*(1+ll)+2*(72-v)-(r-L))/290
chi=(12*(1+lh)+2*(72-u)-(q-L))/290
assert Q('.0671341167826')<clo<chi<Q('.067134116783')
other=(139-root(Q(16891))[1])/145
assert chi-other<Q('.004827')
print('PASS asymptotic coefficients',float(ll),float(chi),float(other),'gap',float(chi-other))
print('PASS CPU seconds',time.process_time())
