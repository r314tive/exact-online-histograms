"""Quadratic rays with a single cap on X+Y. All operations exact.
runpy returns fresh dictionaries. Local function overrides affect only
this single process, in memory. No files are modified by this program.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('sharp2.py'))).items()if not k.startswith('__')})
def config(width):
    global B,w,r,C,L,T0,h,g,v,D,M,x,y,a0,b0,fx,fy,rx,ry,A3,A4
    assert width in (188,189)
    B,x,y=map(Q,(
        ('258.87593259638','69.24488149744','59.97745286170') if width==188 else
        ('258.87909249385','67.10105183710','62.12304736221')))
    r=B-254
    h=(276-B)/4
    g=h if width==188 else Q()
    w=B+24
    v=26+g
    T0=108+v
    D=254-T0
    M=B-T0
    C,L=Q(60),D-60
    assert 0<g+1 and g<=h and 0<v<38
    assert C==60 and L==60-g and M==D+r
    a0=((C+12)*y-12*L)/(D+12)
    b0=y-a0
    fx=T0+floorroot(T0*(T0-x))
    fy=min(D+6+floorroot((D+12)*(D-y)),B+floorroot(B*(B-x-y))-fx)
    rx=floorroot(T0*x)
    ry=floorroot(M*y)
    A3=fx+fy
    A4=rx+ry
    extras[188]={(-2,'0001'):(Q(1,4),*Z[1:]),(-1,'00014'):(Q(3,4),*Z[1:])}
    changes.__globals__.update(params=params0,split=split0,assign=assign0,residual=residual2)
    certified.__globals__.update(modes=modes0,T0=T0,C=C,L=L,M=B,w=w,r=r,x0=a0,y0=b0,A3=A3-T0*K/2,A4=A4)
    print('B,x,y,T,D,v,h,g',*(str(z) for z in (B,x,y,T0,D,v,h,g)))
    print('fx,fy,rx,ry',*(str(z) for z in (fx,fy,rx,ry)))
def params0(r,k):
    assert k==0 and 254+r==B
    return h,v,C,L,M,T0
def split0(r,k):
    m={137:Q(12),127:38-v,8:5*g}
    if g<h:m[188]=4*(h-g)
    assert w+sum(m.values())==324 and min(m.values())>=0
    return m
def assign0(q,r,k,a,b,t,xx=Q(),yy=Q()):
    assert not k # xx,yy are two optional unused basis directions
    m=(B-T0*t-a-b)/B
    u={(2,1):h+(60-h)*m,(2,3):a,(2,4):g+b}
    s={(2,1):108*m,(2,3):3*h+(108-3*h)*m,(2,4):108*t}
    for i,increment in zip(others,(-20,0,20),strict=True):
        u[i,2]=28+8*q[2]+increment*t
        s[i,2]=108-s[2,i]
        for j in others:
            if j!=i:u[i,j]=42+12*q[j]-u[2,j]/2
    s[1,3]=5+3*r/10
    s[1,4]=182-s[1,3]-s[1,2]-sum(u[1,j]for j in [2,3,4])
    s[3,4]=180+s[1,3]-s[3,2]-sum(u[3,j]for j in [1,2,4])
    for (i,j),val in list(s.items()):s[j,i]=108-val
    return u,s
def modes0(q,z):
    if z==1:
        t=(1+q[3]-q[4])/2
        return t,C*t/2,L*t/2,t+q[1]/2,q[2]/2
    s=1-q[2]
    X=x+q[3]*(x*(s-2)+2*fx*(1-s))+q[4]*(x*(s-2)-2*rx*(1-s)+s*T0)
    Y3=y*(s-2)+2*fy*(1-s)
    Y4=y*(s-2)-2*ry*(1-s)+s*M
    Y=y+q[3]*Y3+q[4]*Y4
    a=a0+q[3]*((C+12)*Y3+12*L)/(D+12)+q[4]*a0*Y4/y
    X0=z-(z+1)*s
    H=(1+(q[3]-q[4])*X0+q[1])/2
    G=(1-q[1]-q[3]-q[4]*X0)/2
    return X/T0,a,Y-a,H,G
def run():
    for width in (188,189):
        print('WIDTH',width)
        config(width)
        arrivals()
        for z in (K,Q(1)):
            for j in (1,3,4):
                gap=[]
                for s in (Q(),Q(1,2),Q(1)):
                    q={i:s*(i==j)+(1-s)*(i==2)for i in letters}
                    t,a,b0,H,G=modes0(q,z)
                    gap.append(B-T0*t-a-b0)
                nonnegative(*gap)
            val=certified(z)
            if z!=1:assert val==(12*z+2*(A3+A4))/w
            if z==1:assert val<Q(139,145)
            else:
                print('new exact',width,val,float(val))
                assert (Q('4.6235955946') if width==188 else Q('4.6235980079'))<val<Q('4.623598101')
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    run()
    print('PASS CPU seconds',time.process_time())
