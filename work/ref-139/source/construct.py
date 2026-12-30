"""Replacement for the high-B construction in section 6.
Seed tables are mean + eight zero-sum axis columns. Pure stdlib, no solver.
Parameters r in {0,12}, t in [0,1], g in [0,r q1], z in [-6(q1+q2),6(q1+q2)].
For D=1 take r=12, t=(1+R(q1-q2))/2, g=12 q1, z=6(q1-q2).
For D>=2 use the rational gates in high() and RESULT.ru.md. For n=188
and n=189 the upper limit is a maximum over r=0 and r=12.
All label and state numbers are zero-based. Indices of p,q in formulas 1..4.
"""
import json,gzip,hashlib,copy,runpy,os,sys
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement,permutations
from functools import lru_cache
wd=Path(__file__).resolve().parent
assert __debug__ and os.nice(0)>=15
I=range(1,5)
A=range(5)
Y=[''.join(t)for t in combinations_with_replacement('01234',5)]
E=(None,167,172,177,182)
M=(None,212,324,324,324)
@lru_cache(None)
def key(x,c=-1):
    y=x if c==-1 else ''.join(sorted(x+str(c)))
    return str(Y.index(y))
def S(i,j):
    return '000'+''.join(str(k)for k in I if k not in(i,j))
def T(j):return '000'+str(j)
def add(row,k,x):
    val=Q(row.get(k,0))+x
    assert type(val)==Q and 0<=val<=1,(k,x,val)
    if val:row[k]=str(val)
    else:row.pop(k,None)
def change(law,x,v):
    if len(x)==5:add(law['skip'],key(x),v)
    else:
        for c in A:add(law['read'][c],key(x,c),v)
@lru_cache(None)
def seed(n):
    raw=gzip.decompress((wd/('zero%u.json.gz'%n)).read_bytes())
    expected='0718086be7f0139aae19ebde36799d68e820d2d17396affcb79a0313e89425df'if n==188 else 'f6e3a90ba9c08fe7006fc59e013187f383ff7c772159b084c6a3b62f1f0c6560'
    assert hashlib.sha256(raw).hexdigest()==expected
    doc,axes=json.loads(raw)
    return doc,[(l,c,str(y),tuple(map(Q,x)))for _,l,c,y,*x in axes]
def base(n,p,q):
    assert len(p)==len(q)==4 and min(*p,*q)>=0 and sum(p)==sum(q)==1
    d,axes=seed(n)
    out=copy.deepcopy(d)
    f=out['layers'][2]
    for l,c,y,x in axes:
        row=f[l]['skip'] if c<0 else f[l]['read'][c]
        add(row,y,sum(a*b for a,b in zip(x,(*p,*q),strict=True)))
    return out
def params(n,r):
    assert n in (188,189)and 0<=r<=12
    r=Q(r)
    v=20 if n==188 else 38
    h=(22-r)/4 if n==188 else (76-4*r)/15
    k=Q() if n==188 else (26+r)/15
    F=228+v-h-4*k
    w=F+r+24
    assert 4*h+k==22-r and h+4*k<=12
    assert w+5*(h+k)+50-v==324
    return v,h,k,F,w
def assignment(n,r,q,t,g):
    v,h,k,F,w=params(n,r)
    t,g=map(Q,(t,g))
    assert 0<=t<=1 and 0<=g<=r*q[0]
    A1,A2,A3,A4=182,250+v,288,288
    u={(2,1):k+(60-k)*t+g,(2,3):(34+v-h-4*k)*(1-t)+(h+k)*t,(2,4):h+(60-h)*t}
    s={(2,1):108+(3*h-108)*t,(2,3):108+(r-108)*t-g,(2,4):3*k+(108-3*k)*t}
    for i,b in ((1,-20),(3,0),(4,20)):
        u[i,2]=28+8*q[1]+b*t
        s[i,2]=108-s[2,i]
        for j in (1,3,4):
            if j!=i:u[i,j]=42+12*q[j-1]-u[2,j]/2
    s[1,3]=Q()
    s[1,4]=A1-s[1,2]-sum(u[1,j]for j in I if j!=1)
    s[3,4]=A3-s[3,2]-sum(u[3,j]for j in I if j!=3)-108
    for (i,j),val in tuple(s.items()):s.setdefault((j,i),108-val)
    assert 0<=s[1,4]<=108 and 8<=s[3,4]<=72
    for i,a in enumerate((A1,A2,A3,A4),1):
        vv=v*t if i==2 else v*(1-t) if i==4 else Q()
        assert sum(u[i,j]+s[i,j]for j in I if j!=i)+vv==a
        assert sum(u[j,i]for j in I if j!=i)==84+24*q[i-1]
        for j in I:
            if j==i:continue
            assert 0<=u[i,j]<=60+12*q[j-1] and 0<=s[i,j]<=108
    return u,s,v*(1-t)
def build(n,p,q,r,t,g,z,x=Q(),y=Q()):
    p,q=tuple(map(Q,p)),tuple(map(Q,q))
    r,t,g,z,x,y=map(Q,(r,t,g,z,x,y))
    assert abs(z)<=6*(q[0]+q[1]) and max(abs(x),abs(y))<=1
    v,h,k,F,w=params(n,r)
    u,s,delta=assignment(n,r,q,t,g)
    d=base(n,p,q)
    _,rows,f=d['layers']
    for i,j,e in ((3,4,1),(4,3,-1)):
        u[i,1]+=e*(-1+x/20)
        u[i,2]+=e*y/20
        s[i,j]+=e*(1-(x+y)/20)
    for i,j in permutations(I,2):
        l=E[i]
        keyS=S(i,j)
        ds=s[i,j]-M[i]*Q(f[l]['skip'].get(key(keyS),0))
        du=u[i,j]-27-3*q[i-1]-9*q[j-1]
        assert 0<=u[i,j]<=60+12*q[j-1]
        for ll,factor in ((l,Q(1,M[i])),(l+1,Q(-1,540))):
            change(f[ll],keyS,ds*factor)
            change(f[ll],T(j),du*factor)
            if i in (1,2)and j in (3,4):
                dz=z if (i,j)in ((1,3),(2,4))else -z
                add(f[ll]['read'][0],key(T(j),0),dz*factor)
    for i,sign in ((2,-1),(4,1)):
        l=E[i]
        change(f[l],'0013',sign*delta/M[i])
        change(f[l+1],'0013',-sign*delta/540)
    tr=rows[33]['next_read'][0]
    assert Q(tr['172'])==Q(18,41)
    for l,b in ((172,w),(137,50-v),(13,5*h),(7,5*k)):
        assert l==172 or str(l)not in tr
        if b:tr[str(l)]=str(b/738 if type(b)==Q else Q(b,738))
    law=f[172]
    for word,cnt in [('0134',50-v),('00034',3*h),('0003',h+k),('0004',h),('00013',3*k),('0001',k)]:
        change(law,word,-Q(cnt,324))
    for row in (law['skip'],*law['read']):
        for a,b in row.items():row[a]=str(Q(b)*324/w)
    return d
def cheb(d,x):
    a,b,u,v=Q(1),x,Q(),Q(1)
    for _ in range(d):
        a,b,u,v=b,2*x*b-a,v,2*b+2*x*v-u
    return a,u
def nodes(d):
    if d==1:
        while True:yield (Q(),Q(1))
    lo,hi=1-Q(2,d*d),Q(1)
    assert cheb(d,lo)[0]<0
    while True:
        t=(lo+hi)/2
        y,_=cheb(d,t)
        if y>0:hi=t
        elif y<0:lo=t
        else:raise AssertionError
        a,b=cheb(d,lo)
        rho=(1+lo)*b/(1-a)
        if (rho>0 and (rho+Q(1,1000))**2*(1-hi)>d*d*(1+hi)
            and lo-(1+lo)/rho>2*hi**2-1
            and (d<4 or (lo-(1+lo)*Q(17,10*d*d)>2*hi**2-1 and rho>Q(31*d*d,25)))):
            yield lo,rho
@lru_cache(None)
def design(n,d,B):
    """Upper extension only. D>=2 and prior endpoint < B <= new endpoint.
    To detect an out-of-range request we enclose the outside endpoint too."""
    assert n in (188,189)and d>=2 and type(B)==Q and B>0
    for (h,R),(k,L) in zip(nodes(d),nodes(d-1)):
        best=Q()
        for r in (0,12):
            _,_,_,F,w=params(n,r)
            lim=((F+6)*R+(r+6)*L)/w
            best=max(lim,best)
            if lim>=B:
                lam=B/lim
                if lam<Q(9,10):raise ValueError('use lower part of the interval')
                return r,lam,(h,R),(k,L)
        if B>best+Q(1,1000):raise ValueError('above new endpoint')
        # The preceding test alone would fail to terminate within .001 above
        # the endpoint. Use strict interval bounds from nested brackets.
        if d>=2:
            def upperbound(d,h):
                if d==1:return Q(1)
                # lo=1-2/d^2+m/(2^k d^2); find a dyadic h' above the root.
                x=(1-h)*d*d
                hi=h+Q(1,d*d*x.denominator)
                while hi<1 and cheb(d,hi)[0]<0:hi+=hi-h
                if hi>=1:return None
                # sqrt upper by scaled integer square root.
                from math import isqrt
                y=d*d*(1+hi)/(1-hi)
                l=hi.denominator
                return Q(1+isqrt(y.numerator*l*l//y.denominator),l)
            U0,U1=upperbound(d,h),upperbound(d-1,k)
            if U0 and U1 and all(B*params(n,r)[-1]>(params(n,r)[-2]+6)*U0+(r+6)*U1 for r in (0,12)):
                raise ValueError('above new endpoint')
def high(n,d,B,p,q,x=Q(),y=Q()):
    """Use only the upper extension stated in RESULT.ru.md."""
    B=Q(B);p,q=tuple(map(Q,p)),tuple(map(Q,q))
    if d==1:
        r=12
        v,h,k,F,w=params(n,r)
        R=(w*B-24)/F
        assert Q(1,3)<=B and 0<=R<=1
        t=(1+R*(q[0]-q[1]))/2
        g=12*q[0]
        z=6*(q[0]-q[1])
    else:
        r,lam,(h,R),(k,L)=design(n,d,B)
        s=1-q[0]
        def tilt(d,h,rho):
            a=cheb(d,h)[0]
            return lam*(a-cheb(d,h-(1+h)*s)[0])/((1-a)*s) if s else lam*rho
        X,Y0=tilt(d,h,R),tilt(d-1,k,L)
        t=(1+(q[1]-q[3])*X)/2
        g=r*q[0]*(1+(q[1]-q[3])*Y0)/2
        z=6*(q[1]*X-q[3]*q[0]*Y0)
    return build(n,p,q,r,t,g,z,x,y)
