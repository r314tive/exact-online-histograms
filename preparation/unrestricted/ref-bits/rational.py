"""Independent integer recurrence, exact rational enclosure and derivative checks.
Run from unrestricted with python3 -IBS ref-bits/rational.py.
"""
from fractions import Fraction as Q
import hashlib,sys,os,time
from pathlib import Path
from math import isqrt
assert __debug__
start=time.process_time()
print('host',__import__('platform').system(),__import__('platform').release(),__import__('platform').machine(),sys.version.splitlines()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
print('sha script',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
def T(d,x):
    a,b=x.numerator,x.denominator
    p,q=1,a
    f,g=0,1
    for _ in range(1,d):
        p,q=q,2*a*q-b*b*p
        f,g=g,2*p+2*a*g-b*b*f
    # q=b^d T_d(x), g=b^(d-1) T'_d(x)
    return q,g
def brackets(d):
    lo,hi=Q(1)-Q(2,d*d),Q(1)
    assert T(d,lo)[0]<0 and T(d,hi)[0]>0
    while True:
        t,der=T(d,lo)
        r=Q((lo.numerator+lo.denominator)*der,lo.denominator**d+abs(t))
        yield lo,hi,r
        mid=(lo+hi)/2
        test=T(d,mid)[0]
        assert test!=0
        if test<0:lo=mid
        else:hi=mid
def above(d,x,hi):return (1-hi)*x*x>d*d*(1+hi)
def construct(d,R):
    assert d>=2 and R>=0
    for n,(h,b,r) in enumerate(brackets(d)):
        assert n<2000
        if above(d,R,b):return False,n,None,None
        if r>R and above(d,r+Q(1,4),b) and h-(1+h)/r>2*b*b-1:
            assert h<b and T(d,h)[0]<0<T(d,b)[0]
            return True,n,h,r
def near(d,k):
    for n,(h,b,_)in enumerate(brackets(d)):
        if n>k+16 and b<1:break
    def floor(x):return isqrt((d*d*(1+x)*(1<<(2*k)))//(1-x))
    assert floor(b)-floor(h)<=1
    return Q(floor(h),1<<k),Q(floor(b)+1,1<<k)
def coefficients(d,h,R):
    # T_d(h-(1+h)s), built by polynomial recurrence independently of the scalar one.
    a,b=h.numerator,h.denominator
    prev,cur=[1],[a,-(a+b)]
    for _ in range(1,d):
        nxt=[0]*(len(cur)+1)
        for j,c in enumerate(cur):
            nxt[j]+=2*a*c
            nxt[j+1]-=2*(a+b)*c
        for j,c in enumerate(prev):nxt[j]-=b*b*c
        prev,cur=cur,nxt
    v,g=T(d,h)
    assert cur[0]==v and cur[1]==-(a+b)*g and cur[-1]
    return [R*x/cur[1] for x in cur[1:]]
def evalpoly(d,h,R):
    c=coefficients(d,h,R)
    assert len(c)==d and c[0]==R
    # z(s)/s = g(s); 2 t(q) = 1 + (a-b)g(a+b).
    # At fixed s directional derivatives are affine functions of a-b.
    # Absolute values reach their maxima at a-b = +/-s.
    denom=31
    for j in range(denom+1):
        s=Q(j,denom)
        g,dg=Q(),Q()
        for v in reversed(c):g,dg=s*g+v,s*dg+g
        assert abs(s*g)<=1 and abs(g)<=R
        assert abs(g+s*dg)<=2*R and abs(g-s*dg)<=2*R
    return max(v.denominator.bit_length()for v in c)
count=0
for d in (*range(2,17),24,32,48,64,100):
    low,high=near(d,64)
    rows=[]
    for R in [Q(),Q(1,1000),Q(d*d),low,high,Q(2*d*d)]:
        ok,n,h,r=construct(d,R)
        assert ok==(R<=low)
        if ok:assert 0<=R<r
        if R==low:
            bits=evalpoly(d,h,R)
            rows.append((n,bits))
        elif R==high:rows.append(n)
        count+=1
    print('d',d,'near lower (steps, coefficient denominator bits) / upper rejection steps',*rows)
print('cases',count,'PASS, CPU seconds',round(time.process_time()-start,2))
