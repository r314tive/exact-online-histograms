"""Non-rigorous search, followed by rounding to rational power coefficients.
Run finite.py independently to establish all inequalities used in the report.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('numbers.py'))).items()if not k.startswith('__')})
from fractions import Fraction as Q
import gzip,json,time
from itertools import zip_longest
d=Path(__file__).resolve().parent
def phase(n,roots,x=.5):
    theta=2*asin(sqrt(x))
    lo,hi=0,pi/n
    for _ in range(55):
        a=(lo+hi)/2
        y=cos(a)
        h=[]
        for z in roots:
            b=1/((1+y)*z);a0=1-y*b
            h.append(b/(a0+cm.sqrt(a0*a0-b*b)))
        def arg(v):return n*v+2*sum(cm.phase(1+c*cm.exp(-1j*v)) for c in h)
        if arg(a)>=theta:hi=a
        else:lo=a
    assert abs(arg(a)-theta)<1e-10
    return a,y,h,arg
def nodes(n,roots,x=.5):
    a,c,h,arg=phase(n,roots,x)
    ans=[]
    for i in range(1,n+1):
        lo,hi=a,pi
        for _ in range(58):
            mi=(lo+hi)/2
            if arg(mi)>=i*pi:hi=mi
            else:lo=mi
        ans.append(round(10**12*(c-cos(mi))/(1+c)))
    return ans
def add(*parts):return tuple(map(sum,zip_longest(*parts,fillvalue=0)))
def mul(f,a):return tuple(f*x for x in a)
def rnd(x):return Q(round(10**14*x),10**14)
def cheby(n,c):
    v=[(Q(1),),(c,-1-c)]
    for i in range(2,n+1):
        v.append(add(mul(2*c,v[-1]),(Q(),*mul(-2-2*c,v[-1])),mul(-1,v[-2])))
    return v
def P(n,M,roots,x=.5):
    a,c,h,arg=phase(n,roots,x)
    coeff=[complex(-M)]
    for z in h:
        coeff=add(coeff,(0,*mul(2*z,coeff)),(0,0,*mul(z*z,coeff)))
        coeff=mul(1/(1+2*c*z+z*z),coeff)
    assert max(map(lambda y:abs(y.imag),coeff))<1e-8
    v=cheby(n,rnd(c))
    return add(*(mul(rnd(k.real),v[abs(n-i)])for i,k in enumerate(coeff)))
def fix(a,x):return (x,*a[1:])
def mix(a,mid):
    g=Q(1,10**7)
    return add(mul(1-g,a),mul(g,mid))
def encode(a):return [round(Q(x)*10**21) for x in a]
def angles(n):
    j=peak(lambda x:x+A(n,x)+A(n-1,1-x))[0]
    rows={'K':nodes(n,[]),'S1':nodes(n,[],j),'S2':nodes(n-1,[],1-j)}
    if n>=8:
        rows['W']=nodes(n,[6])
        for z in [115,117]:
            L=z/2
            f=lambda y:6+L*weighted(n,[-L/12],y)/2+L*A(n,1-y)
            k=peak(f)[0]
            rows['Y%d+'%z]=nodes(n,[-L/12],k)
            rows['Y%d-'%z]=nodes(n,[],1-k)
    return rows
def data(n,branch):
    Z=fix(P(n,1,[]),Q())
    f=mul(Q(1,2),add((1,),Z))
    g=add((1,),mul(-1,f))
    C=Q(60)
    if branch=='finite':
        if n==3:r,beta=Q(53,18),Q(53,9)
        elif n%2==0:r,beta=Q(217,10*n*n),Q(58,n*n)
        else:r,beta=Q(28,n*n),Q(56,n*n)
        L=Q(109,2)+r/4
        v=cheby(n,rnd(cos(pi/(2*n))))
        G=add((Q(n,2),),*(mul(n-j,v[j])for j in range(1,n)))
        B=(Q(),*mul(beta,G))
        flip=bool(n%2)
        if flip:
            t2,t4=g,f
            a2,a4=mul(C+r,g),add(mul(C+r,f),mul(-1,B))
            b2,b4=mul(L,g),add(mul(L,f),B)
        else:
            t2,t4=f,g
            a2,a4=add(mul(C,f),B),mul(C,g)
            b2,b4=add(mul(L+r,f),mul(-1,B)),mul(L+r,g)
    else:
        r,L,flip=Q(12),Q(115,2),True
        t2,t4=g,f
        W=fix(P(n,72,[6]),Q())
        a2,a4=[mul(Q(1,2),add((72,-12),mul(u,W)))for u in (-1,1)]
        F=lambda y:6+float(L)*weighted(n,[-float(L)/12],y)/2+float(L)*A(n,1-y)
        z=rnd(peak(F)[0])
        b4=fix(mul(Q(1,2),add((L,12),P(n,L,[-float(L)/12],float(z)))),z*L)
        b2=fix(mul(Q(1,2),add((L,),mul(-1,P(n,L,[],float(1-z))))),z*L)
    roots=dynamic(3,1/3)
    xi=rnd(peak(lambda x:x+weighted(n,roots,x)/2+A(n-1,1-x))[0])
    h0=(1-xi if flip else xi)
    w=(1,0,0,-Q(1,3))
    h2=fix(mul(Q(1,2),add(w,mul(-1 if flip else 1,P(n,1,roots,float(xi))))),h0)
    f4=fix(mul(Q(1,2),add((1,),mul(1 if flip else -1,P(n-1,1,[],float(1-xi))))),h0)
    curves=[mix(v,(u,))for v,u in zip((t2,t4,a2,a4,b2,b4),(Q(1,2),Q(1,2),C/2,C/2,L/2,L/2))]
    curves.extend([mix(h2,mul(h0,w)),mix(f4,(h0,))])
    return {'r':str(r),'flip':flip,'curves':list(map(encode,curves))}
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    results={}
    for n in range(3,18):
        record={'nodes':angles(n)}
        if n<=16:record['finite']=data(n,'finite')
        if n>=8:record['weighted']=data(n,'weighted')
        results[n]=record
    raw=json.dumps(results,separators=(',',':'),sort_keys=True).encode()
    file=d/'finite.json.gz'
    if not file.exists():file.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(file.read_bytes())==raw
    print(file.name,len(raw),file.stat().st_size,sha256(raw).hexdigest(),'CPU seconds',time.process_time())
