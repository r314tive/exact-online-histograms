"""Exact verifier of the high-degree rational examples and comparisons.
No floating point except the display. Requires the structural checks in skew.py.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import comb,lcm,prod
from itertools import zip_longest, combinations
import os,json,gzip,time,platform,sys
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
def add(*a):return tuple(map(sum,zip_longest(*a,fillvalue=0)))
def mul(c,a):return tuple(c*x for x in a)
def sub(a,b):return add(a,mul(-1,b))
def bern(a,n):
    assert len(a)<=n+1
    return tuple(sum(a[k]*Q(comb(i,k),comb(n,k))for k in range(min(i+1,len(a))))for i in range(n+1))
def halves(a):
    t=list(a)
    m=len(a)-1
    lo=[];hi=[]
    for j in range(m+1):
        lo.append(t[0]<<(m-j));hi.append(t[-1]<<(m-j))
        t=[x+y for x,y in zip(t,t[1:])]
    return lo,list(reversed(hi))
def rays_ok(curves,n,ok):
    b=[bern(a,n)for a in curves]
    d=lcm(*(x.denominator for v in b for x in v))
    def tree(v,depth):
        global count,deep
        deep=max(depth,deep);count+=1
        if all(ok(*col)for col in zip(*v,strict=True)):return
        assert depth<38,('failed',n,curves)
        left,right=zip(*(halves(t)for t in v),strict=True)
        tree(left,depth+1)
        tree(right,depth+1)
    tree([[int(x*d)for x in t]for t in b],0)
def positive(v,n):
    rays_ok([v],n,lambda x:x>=0)
def rational_interpolation(nodes,n):
    t=[Q(k,10**12)for k in nodes]
    assert len(t)==len(set(t))==n and min(t)>0 and max(t)<=1
    return [(x,prod(y/(y-x)for y in t if x!=y)/x)for x in t]
def prior(n,h):
    def numbers(key,m=n):return rational_interpolation(h[key],m)
    # Derivative at zero is sum_i lambda_i (P(x_i)-P(0)).
    # Any rational, distinct nodes in (0,1] yield valid upper bounds.
    K=sum(abs(c)for t,c in numbers('K'))
    def upper(L,x):return sum(max(0,c)-c*x for t,c in L)
    s1=numbers('S1');s2=numbers('S2',n-1)
    S=max(x+upper(s1,x)+upper(s2,1-x) for x in [Q(),Q(1,2)])
    comp=[]
    if n<=16:
        r=Q(53,18) if n==3 else (Q(217,10*n*n)if n%2==0 else Q(28,n*n))
        u=Q(485,2)+5*r/4
        comp.append(('fin188',(u*K+12*S)/(u+24)))
    if n>=8:
        W=sum((72-12*t)*abs(c)for t,c in numbers('W'))
        for m in (115,117):
            L=Q(m,2);plus=numbers('Y%d+'%m);minus=numbers('Y%d-'%m)
            Y=max(sum((L+12*t)*max(0,c)-c*x for t,c in plus)+sum(L*max(0,-c)+c*x for t,c in minus) for x in [Q(),L])
            comp.append(('w188_'+str(m),(128*K+W+Y+12*S)/(224+L)))
    return K,max(comp,key=lambda pair:pair[1])
def direction(fn,k,i,j):
    zero=fn[1][0]
    assert fn[2][0]==zero==fn[4][0]
    ui=fn[i][1:]if i!=3 else ()
    uj=fn[j][1:]if j!=3 else ()
    radial=tuple(t*v for t,v in enumerate(fn[k][1:]))
    return add(ui,mul(-1,uj),mul(int(i!=3)-int(j!=3),radial))
def check(n,case,K):
    r=Q(case['r']);flip=case['flip']
    assert type(flip)is bool and 0<=r<=12
    h=(22-r)/4
    C,L,T,w=Q(60),60-h,134+h,278+r
    cap=C+L+r
    t2,t4,a2,a4,b2,b4,H2,F4=[tuple(Q(v,10**21)for v in z)for z in case['curves']]
    assert len(F4)<=n
    assert all(x[0]==y[0]for x,y in [(t2,t4),(a2,a4),(b2,b4),(H2,F4)])
    assert 0<=a2[0]<=C and 0<=b2[0]<=L
    one=(Q(1),)
    for t,a,b,m in [(t2,a2,b2,Q()),(t4,a4,b4,Q(12))]:
        for v in [t,sub(one,t),a,sub((C+12,-12),a),b,sub((L,m),b),sub((cap,),add(a,b))]:
            positive(v,n)
    # q2 ray uses z=s^3/3, a majorant of (s-2/3)_+.
    for v in [H2,sub((1,0,0,-Q(1,3)),H2),F4,sub(one,F4)]:positive(v,n)
    H4=add(F4,(0,*mul(-1,F4)),(0,int(flip)))
    sign=1-2*int(flip)
    target=sign*(T*(t2[1]-t4[1])+a2[1]-a4[1]+b2[1]-b4[1]+12*(H2[1]-H4[1]))
    assert target>Q(17,20)*K*w
    # Each entry is affine at fixed s=1-q3. Derivatives at this s
    # are affine there too, so checking the three rays is sufficient.
    t={1:(t2[0],),2:t2,4:t4}
    a={1:(a2[0],),2:a2,4:a4}
    b={1:(b2[0],),2:b2,4:b4}
    H={1:(H2[0],1-H2[0]),2:H2,4:H4}
    for i,j in combinations(range(1,5),2):
        for k in (1,2,4):
            dt,da,db,dh=[direction(fn,k,i,j) for fn in (t,a,b,H)]
            # Absolute bound after signs. One includes nonzero inputs
            # and two cover |dH| and |dH-dG|. Also |dG|<=1.
            u=(int(flip)*(int(i==4)-int(j==4)),)
            rows=[(target,),mul(T,dt),da,db,mul(12,dh),mul(12,sub(dh,u)),(12,)]
            rays_ok(rows,n-1,lambda lim,t0,a0,b0,h0,g0,f0:abs(t0)+abs(a0)+abs(b0)+max(abs(h0),abs(g0),f0)<=lim)
    return target/w
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    raw=gzip.decompress(Path(__file__).with_name('finite.json.gz').read_bytes())
    print('finite.json.gz raw sha',sha256(raw).hexdigest())
    cert=json.loads(raw)
    count=deep=0
    print('n previous upper example exact lower ratio using K upper')
    for n in range(3,18):
        record=cert[str(n)]
        K,(oldref,old)=prior(n,record['nodes'])
        results={key:check(n,v,K)for key,v in record.items()if key!='nodes'}
        key=max(results,key=results.get)
        best=results[key]
        print(n,oldref,'%.10f'%float(old),key,best,'%.10f'%float(best),'%.10f'%float(best/K),flush=True)
        assert best>old
    print('PASS 3-17. Bernstein cells',count,'max depth',deep,'CPU seconds',time.process_time())
