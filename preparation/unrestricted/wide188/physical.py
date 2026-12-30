"""Decode the two pure labels and the four suppliers on all eight stored endpoint tables."""
from fractions import Fraction as Q
from pathlib import Path
import runpy, os,sys
assert __debug__
here=Path(__file__).resolve().parent
ctx=runpy.run_path(str(here/'arc.py'))
arc=ctx['arc']
zero=arc['zero']
index=arc['index']
K=(44,33,26,20)
for (lo,hi,L,R),(s,t)in zip(ctx['segments'],[(Q(1,3),Q(1,3)),(Q(1,3),Q(1,3)),(Q(47,153),Q(1,3)),(Q(2,7),Q(3,8))],strict=True):
    for d,tag in ((lo,L),(hi,R)):
        doc,T,Z=arc['load'](here/tag)
        low=(8-hi*(1-s))/(2-s-t)
        for k,r,w,sign in ((187,s,low+hi,1),(186,t,low,-1)):
            assert 69*T[k][45,-1]==w
            assert not any(Z[k][key][j]for key in Z[k]for j in range(5,9))
            for p in range(4):
                z=Q(sign,1)/hi*((p==3)-(p==2))
                law={(-1,index[0,0,2,3,4]):r}
                for c in range(5):
                    for y,h in (([0,0,2,4],z),([0,0,2,3],-z)):
                        law[c,index[tuple(sorted([*y,c]))]]=(1-r)/2+h
                assert {key:arc['value'](v,p,0)for key,v in Z[k].items()}==law
        for i,k in enumerate(K,1):
            l=170+5*(i-1)
            assert T[l]=={(k,0):2*d/123,**{(k+1,h):d/69 for h in range(1,5)if i!=h}}
        print('PASS pure lambdas at d',d,'special denominator',hi,'h masses',low+hi,low,'column d on all N,R')
