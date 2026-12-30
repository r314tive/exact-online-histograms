from pathlib import Path
import runpy, os, sys, platform, hashlib
from fractions import Fraction as Q
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
r=runpy.run_path(str(u/'common/rows.py'))
globals().update({k:v for k,v in r.items()if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
def val(*args):
 z=basis.reduce(lin(*args)|{-2:Q(1)})
 a=z.pop(-2)
 return {k:x/a for k,x in z.items()}
def chk(*args):assert not val(*args),val(*args)
def desc(*args):
 return ' '.join((str(v)+'*'+str(lp.var[k]if k!=-1 else 1))for k,v in val(*args).items())
def y(s,b,t):return lin(*[(1,P((t,b),a(b,x)))for x in notin(s,b)])
def show(r=1,j=2):
 for i in notin(j):
    print('K/R',j,i,support((K[j],i)),support(R(j,i)))
    for k in notin(j):
        v=V(j,k)
        print(k,'K+R',desc((alpha,proj((K[j],i),v)),(beta,proj(R(j,i),v))))
        print(k,'K-R',desc((alpha,proj((K[j],i),v)),(-beta,proj(R(j,i),v))))
 for k in notin(j):
    print('h',k,desc((beta,proj(h(j),V(j,k)))))
if __name__=='__main__':show()
