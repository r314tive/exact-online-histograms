"""Coefficientwise exact inequalities for D >= D0, using T=D-D0."""
from math import factorial
from itertools import zip_longest

def times(*args):
    c=[1]
    for b in args:
        t=[0]*(len(c)+len(b)-1)
        for i,x in enumerate(c):
            for j,y in enumerate(b):
                t[i+j]+=x*y
        c=t
    return c

def sign(a,b):
    v=[x-y for x,y in zip_longest(a,b,fillvalue=0)]
    if v[0]>0 and min(v)>=0:return 1
    if v[0]<0 and max(v)<=0:return -1
    return 0
def row(D0,K,i):
    # T_{K,i} in rational form.
    def falling(k):return times(*([D0-r,1] for r in range(2,k+2)))
    return (times([D0-K,1],falling(i),[factorial(K-i)]),
            times([K-i],falling(K-i),[factorial(i)]))
def test(D0,strict):
    num=[2*D0+1,2] if strict else [1]
    den=[2*D0,2] if strict else [1]
    for K in (3,4):
        for k in (K,K+2):
            for i in range(k-1):
                a,b=row(D0,k,i)
                c,d=row(D0,k,i+1)
                assert sign(times(c,b),times(a,d))==1
        table=[]
        for i in range(K):
            a,b=row(D0,K,i)
            out=''
            for j in range(K+2):
                c,d=row(D0,K+2,j)
                if sign(times(a,d,den),times(b,c,num))==1:out+='>'
                else:
                    assert sign(times(c,b,den),times(a,d,num))==1,(D0,K,i,j)
                    out+='<'
            table.append(out)
        print('D >=',D0,'separation',strict,'K',K,'vs',K+2,table)
assert __debug__
test(11,False)
test(1000,True)
# Growth base at D=1000 then the ratio of successive terms is >1.
assert 31**80 > 20**80 * 1000**5
assert 31**2 * 1000**125 > 20**2 * 1001**125
assert 608*20>391*31
assert 390**2 < 609*255
# (1+1/(5D))^2 < 1+1/(2D) and delta/(1+delta) >= 1/(6D).
print('transfer constants and growth checked')
