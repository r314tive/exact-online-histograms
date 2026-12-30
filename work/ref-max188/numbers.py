"""Diagnostic approximations for the weighted functions, not a certificate."""
from math import *
import cmath as cm
import sys,os,platform
from pathlib import Path
from hashlib import sha256
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
def K(D):return D/tan(pi/(4*D))
def A(D,x):
    if x==0:return D*D
    if x==1:return 0
    return D*sqrt(x*(1-x))/tan(asin(sqrt(x))/D)
def peak(f):
    lo,hi=0,.5
    for _ in range(53):
        a,b=(lo*2+hi)/3,(lo+2*hi)/3
        if f(a)>f(b):hi=b
        else:lo=a
    return (lo+hi)/2,max(f(lo),f(hi),f(0),f(.5))
def weighted(n,roots,x=.5):
    theta=2*asin(sqrt(x))
    if theta==0:return 0
    lo,hi=0,pi/n
    for _ in range(55):
        a=(lo+hi)/2
        y=cos(a)
        h=[]
        for z in roots:
            b=1/((1+y)*z);a0=1-y*b
            h.append(b/(a0+cm.sqrt(a0*a0-b*b)))
        t=cm.exp(-1j*a)
        phi=n*a+2*sum(cm.phase(1+c*t) for c in h)
        if phi>=theta:hi=a
        else:lo=a
    d=n-2*sum((c*t/(1+c*t)).real for c in h)
    return sin(theta)*d/tan(a/2)
def S0(n):return peak(lambda x:x+A(n,x)+A(n-1,1-x))[1]
def dynamic(m,delta):return [delta**(-1/m)*cm.exp(2j*pi*i/m) for i in range(m)]
def tables(n,deg=3,delta=1/3):
    K0=K(n)
    S=S0(n)
    roots=dynamic(deg,delta)
    def r0(x):return x+weighted(n,roots,x)/2+A(n-1,1-x)
    xo,Sk=peak(r0)
    Sfixed=r0(.5)
    r=53/18 if n==3 else (21.7 if not n%2 else 28)/n**2
    fin188=((242.5+1.25*r)*K0+12*S)/(266.5+1.25*r)/K0
    fin189=((254+r)*K0+12*S)/(278+r)/K0
    finNow=((254+r)*K0+12*Sk)/(278+r)/K0
    def branch(T,C,L,M,S0):
        Wminus=(C+12)*weighted(n,[(C+12)/12])
        def b0(y):return 6+L*weighted(n,[-L/12],y)/2+L*A(n,1-y)
        u,Y=peak(b0)
        return (T*K0+Wminus+Y+12*S0)/M/K0
    w188=branch(128,60,58.5,282.5,S)
    w189=branch(134+28/15+38/15,60-38/15,60-28/15,290,S)
    wNow=branch(136.5,60,57.5,290,Sk)
    wfixed=(136.5*K0+72*weighted(n,[6])+6+57.5*(weighted(n,[-57.5/12])+K0)/2+12*Sfixed)/290/K0
    return [n,xo,S,Sk,fin188,fin189,finNow,w188,w189,wNow,wfixed]
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    print('D xi S_old S_new fin188 fin189 finNew w188 w189 wNew wFixed')
    for n in list(range(3,18))+[20,30,50,100]:
        print(*('%0.10f'%v if not isinstance(v,int)else v for v in tables(n)))
    for d in [1/2,1/3]:
        t=pi/2-asin(sqrt(1-d))
        lam=2/pi*(t-sqrt((1-d)/(2-d))*atan(sqrt(d*(2-d))/(1-d)))
        loss=(12+2*(72-sqrt(72*60))-(sqrt(57.5*69.5)-57.5))/290
        new=loss+12*lam/290
        print('d',d,'lambda clip',lam,'base',loss,'clip',new,'diff vs necessary',new-(139-sqrt(16891))/145)
        deg=round(1/d)
        lpol=sum((1-cm.sqrt(1-1/z)).real for z in dynamic(deg,d))
        print('deg',deg,'polynomial loss',lpol,'ratio loss',loss+12*lpol/290)
