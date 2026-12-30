"""Numerical illustration only. The derivative correction itself is algebraic."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('numbers.py'))).items()if not k.startswith('__')})
def compare(n,C,L,T,w):
    S=S0(n)
    W=(C+12)*weighted(n,[(C+12)/12])
    K0=K(n)
    def y(x):
        if not x:return L*(n-1+sqrt(1+12/L))**2
        return 12*x+L*weighted(n,[-L/12],x)/2+L*A(n,1-x)
    def orig(x):return y(x)+6-12*x
    old,z=peak(orig)
    new,u=peak(y)
    def edge(p):return (T*K0+W+12*S+p)/w/K0
    print(n,w,'lambda reported/corrected','%.10f'%old,'%.10f'%new,'B/K reported/corrected','%.12f'%edge(z),'%.12f'%edge(u),'diff Y','%.9f'%(z-u))
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    for name in ['REPORT.ru.md','numbers.py']:
        path=Path(__file__).resolve().parents[1]/'ref-envelopes'/name
        print(name,sha256(path.read_bytes()).hexdigest())
    for n in (8,13,28,100):
        compare(n,60,58.5,128,282.5)
        compare(n,60-38/15,60-28/15,134+66/15,290)
    for d in (1/2,1/3):
        lam=2/pi*(asin(sqrt(d))-sqrt((1-d)/(2-d))*atan(sqrt(d*(2-d))/(1-d)))
        loss=(12+2*(72-sqrt(72*60))-(sqrt(57.5*69.5)-57.5))/290
        new=loss+12*lam/290
        print('d',d,'lambda clip',lam,'base',loss,'clip',new,'diff vs necessary',new-(139-sqrt(16891))/145)
