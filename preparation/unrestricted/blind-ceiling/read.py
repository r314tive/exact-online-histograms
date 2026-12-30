from pathlib import Path
import runpy, os, sys
from fractions import Fraction as Q
wd=Path(__file__).resolve().parent
assert __debug__
env=runpy.run_path(str(wd.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
gamma,omega=Q(45,112),Q(15,112)
def Nx(i):return K[i],0
def Zx(i):return K[i]+2,0
def Px(i):return K[i]+1,0
def Wx(i):return W[i],0
def Qa(i):return (K[i],i)
def sig(i,p):return sub(i,p)
def dump(v):
    print('nz',len(v))
    for k,t in sorted(v.items()):print(t,lp.var[k]if k>=0 else k)
def residual(v):
    out=basis.reduce(v|{-2:Q(1)})
    return {i:Q(t,out[-2])for i,t in out.items()if i!=-2}
if __name__=='__main__':
    i=2;r=1
    for z in [(K[i]+n,r) for n in range(6)]+[(W[i],r),h(i),B(i),H,Nx(i),Zx(i),Wx(i),Px(i),Qb(i),M(i),R(i,3)]+list(Z(r,i)):
        print(z,'A' if z in all854 else '','S',support(z))
        print('  ',list(map(short,foot(z)&edges(1))))
    print('mixed rows')
    print(*(z for z in all854 if shared0(z) and foot(z)&edges(r)),sep=',')
    for j in I:
        print('sub',j,sig(r,j))
