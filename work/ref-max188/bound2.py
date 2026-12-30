"""A rational two-ray majorant at degree two. No optimization required."""
from fractions import Fraction as Q
import hashlib,sys,platform,os,time
from pathlib import Path
from math import isqrt
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
sqrt2_hi=Q('1.414213562373096')
assert sqrt2_hi**2>2
K=2+2*sqrt2_hi
t,u,v=map(Q,['0.7076893207096973','0.6848268479079597','0.7065237613509168'])
theta=(1/v-1/u)/(1/t-1/u)
assert 0<theta<1
assert 1/v-theta/t-(1-theta)/u==0
B=v+theta*(2+t+1/t)
constant=12*K+(1-theta)*(520+266*u+254/u)
limit=Q('4.623633218')
assert max(B,constant/24)<limit
print('two-ray coefficients',B,constant/24)
print('decimals',float(B),float(constant/24))
# Complementary transfer i,k on the other base. Monotone upper bounds
# on entire subrectangles. Dyadic subdivision only where needed.
def sqrt_hi(x):
    k=10**14
    r=Q(isqrt(int(x*k*k))+1,k)
    assert r*r>=x
    return r
def box(a,b,c,d,level=0):
    global count,deep,mx
    count+=1;deep=max(deep,level)
    g=min(2*d,2*(1-a+sqrt_hi(1-a)))+min(2*(b+sqrt_hi(b)),1+2*(1-c+sqrt_hi((1-c)*(3-a-c))))
    if g<Q(14,3):
        mx=max(mx,g)
        return
    assert level<20
    h=(a+b)/2;j=(c+d)/2
    for p,r in ((a,h),(h,b)):
        for t0,v0 in ((c,j),(j,d)):box(p,r,t0,v0,level+1)
count=deep=0
mx=Q()
box(Q(),Q(1),Q(),Q(1))
print('reverse bound',mx,'<14/3 rectangles',count,'depth',deep)
rest=[Q(58,61)*K,Q(50,53)*K,4*Q(139,145),(266*K+56)/290,(266*K+48)/290,(266*K+12)/290]
print('other bounds',*map(float,rest))
assert max(rest)<limit
lb=Q(2615784762857433740613,565746990200000000000)
assert 0<limit-lb<Q('0.000038558')
print('rational interval',lb,limit,'gap',float(limit-lb))
print('PASS CPU seconds',time.process_time())
