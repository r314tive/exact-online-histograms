"""Cross-check inverse-branch inequalities using the unfactored shifted polynomial."""
from fractions import Fraction as F
from math import factorial, comb

def shifted(k,sign,cap):
    # p(k + sign*cap*t)
    b=[F(1,factorial(D-1))]
    for j in range(D):
        b=[a*(k-j)+c*sign*cap for a,c in zip(b+[0],[0]+b)]
    return b
def deriv(b):
    return [v*i for i,v in enumerate(b)][1:]
def dif(a,b):
    n=max(len(a),len(b))
    return [u-v for u,v in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]
def pos(b,weak=False):
    n=len(b)-1
    B=[sum(b[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
    if min(B)<0 or not weak and min(B)==0:
        raise ArithmeticError(B)
def ratio(k,sign,s,lo,hi,limit):
    # verify lo <= abs(displacement) / p < hi
    cap=F(s)
    b=shifted(k,sign,cap)
    pos(deriv(b))
    pos([sum(b)-F(limit)])
    a=b[1:]
    pos(dif([cap/F(lo)],a),True)
    pos(dif(a,[cap/F(hi)]),True)
    return b,a
for D in (5,7):
    if D==5:
        g,a=ratio(1,-1,'.25','3.5','4','.06')
        pos(deriv(a))
        pos(dif(shifted(0,1,F('.07')),shifted(1,-1,3*F('.07'))),True)
        pos(dif(shifted(0,1,F('.036')),shifted(1,-1,F('.12'))),True)
        f,a=ratio(1,-1,'.125','3.5','4','.028')
        pos(deriv(a))
        pos(dif([F('.125')/3],deriv(f)))
        f,a=ratio(2,1,'.25','6','7','.028')
        pos(dif([],deriv(a)),True)
        ratio(3,-1,'.16','4','5','.028')
        z=shifted(0,1,F('.034'))
        pos(dif(deriv(z),[F('.034')*5/6]))
        pos([sum(z)-F('.028')])
    else:
        for k,lo,hi in [(1,3,6),(2,15,20),(3,20,21),(4,12,20),(5,6,8)]:
            ratio(k,(-1)**k,'.125',lo,hi,'.0035')
        f=shifted(1,-1,F(1))
        pos(dif([0,F(1,6),F('1.3')/6],f),True)
        g=shifted(3,-1,F(1))
        pos(dif([0,F(1,20),0,-F(1,20)],g),True)
        z=shifted(0,1,F('.004'))
        pos(dif(deriv(z),[F('.004')*10/11]))
        pos([sum(z)-F('.0035')])
    print("D=%d shifted polynomial and derivative bounds PASS"%D)
