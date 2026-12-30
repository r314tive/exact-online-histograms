"""Rational near-extremal polynomials for every admissible rational slope.
The proof of termination is given in the paper. No trig functions are used.
"""
from functools import lru_cache
from fractions import Fraction as Q
import sys,os
if not __debug__:raise SystemExit('use python3 -IBS')
def cheb(d,x):
    v,w=Q(1),x
    a,b=Q(0),Q(1)
    for _ in range(d):
        v,w,a,b=w,2*x*w-v,b,2*w+2*x*b-a
    return v,a
def above(d,r,x):
    # Test r larger than K_D when x bounds cos(pi / (2D)) from above.
    return r>0 and r*r*(1-x)>d*d*(1+x)
@lru_cache(maxsize=256)
def certificate(d,R):
    if d<1 or R<=0:raise ValueError('degree and slope must be positive')
    if d==1:
        if R>1:raise ValueError('degree one, slope > 1')
        return Q(),Q(1),Q(1),0
    lo=1-Q(2,d*d)
    hi=Q(1)
    assert cheb(d,lo)[0]<0
    steps=0
    while True:
        m=(lo+hi)/2
        steps+=1
        value=cheb(d,m)[0]
        assert value # cos(pi/(2d)) is irrational for d>1
        if value>0:hi=m
        else:lo=m
        if above(d,R,hi):raise ValueError('requested polynomial slope exceeds the sharp bound')
        y,s=cheb(d,lo)
        r=(1+lo)*s/(1+abs(y))
        if r>R and above(d,r+Q(1,4),hi) and lo-(1+lo)/r>2*hi**2-1:
            return lo,hi,r,steps
def admit(d,R,cert):
    h,u,r,n=cert
    assert d>=1 and R>0
    if d==1:
        assert R<=1 and r==1 and h==0
        return True
    y,s=cheb(d,h)
    assert 1-Q(2,d*d)<=h<u<=1 and y<0<cheb(d,u)[0]
    assert r>R and r*(1-y)==(1+h)*s
    assert above(d,r+Q(1,4),u)
    assert h*r-1-h>(2*u*u-1)*r
    return True
def z(d,R,x):
    assert 0<=x<=1
    if d==1:
        certificate(d,R)
        return R*x
    h,u,r,n=certificate(d,R)
    a=cheb(d,h)[0]
    b=cheb(d,h-(1+h)*x)[0]
    v=R*(a-b)/(r*(1-a))
    assert abs(v)<=min(1,R*x)
    return v
def scale(d,R,q,i,j):
    assert len(q)==4 and min(q)>=0 and sum(q)==1 and i!=j
    s=q[i]+q[j]
    return (1+(q[i]-q[j])*(z(d,R,s)/s if s else R))/2
def tests():
    n=0
    for d in (1,2,3,4,5,7,10,12,16,24,32,49):
        slopes=[Q(1,100),Q(d*d)]
        if d>=3:slopes.append(Q(6,5)*d*d)
        if d==2:
            # 4.828... < K2 = 2+2 sqrt(2), by integer comparison.
            from math import isqrt
            y=10**30
            r=Q(2)+2*Q(isqrt(2*y*y),y)
            slopes.append(r)
            try:certificate(d,r+Q(2,y))
            except ValueError:pass
            else:raise AssertionError
        for R in slopes:
            cert=certificate(d,R)
            assert admit(d,R,cert)
            for x in (Q(1,3),Q(1,11),Q(1,10**18)):
                a=scale(d,R,(x,Q(),1-x,Q()),0,1)
                b=scale(d,R,(Q(),x,1-x,Q()),0,1)
                assert a+b==1 and abs(a-b)<=min(Q(1),R*x)
            assert (a-b)/x>=R*(1-Q(1,10**10))
            n+=1
        try:certificate(d,Q(2*d*d))
        except ValueError:pass
        else:raise AssertionError
        print('PASS rational Chebyshev degree',d,'tests',len(slopes),'last bisections',cert[-1])
    print('PASS rational tilt certificates',n)
if __name__=='__main__':tests()
