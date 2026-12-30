"""Cross-check every bound returned by chart.py by direct substitution,
without using the integer bisection helpers. This is supplementary to verify.py."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import chart as c
if not __debug__:raise SystemExit('enable assertions')
R,J=2**40,1024
def z(k,n,h,lower):
    assert 3*(R+k)**2>=R*R and k>=-R
    lhs=(k+R)**3-(k+R)*R**2
    assert (lhs*h<=n*R**3 if lower else lhs*h>=n*R**3)
def verify():
    end=93;count=0
    for lo,hi in c.ranges():
        assert lo==end and lo<hi<=3456
        end=hi
        C,F,G,D=c.chart(lo,hi)
        for t,(zero,s,v,d) in zip((lo,hi),C):
            assert zero==0
            z(R-s,9*t,125,True)
            z(R-v,t,1,True)
            e=(R*(hi-lo)**2+2*lo*lo-1)//(2*lo*lo)
            z(d+R-e,13*t,20,False)
        for i in range(-433,J+1):
            count+=1
            q=(J+i)**3-(J+i)*J**2
            A,m,v,k=F[i]
            assert v*J==i*R
            z(m,9*q,125*J**3,False)
            d=R//J**2-k
            z(d,13*q,20*J**3,True)
            z(d+1,13*q,20*J**3,False)
            if i<=159:
                w=D[i]-R-d-1
                assert 3*w**2<R*R and (w*R**2-w**3)*20*J**3>=13*q*R**3
            # A/R >= L((6/lo)P(i/J))/(6/lo), or the global secant.
            if i>0 and A*10*J**3>=11*q*R:pass
            else:
                den=lo*R;num=6*A
                assert 27*(6*q)**2<4*(lo*J**3)**2
                assert 3*(den-num)**2>=den**2 and num<den
                assert ((num-den)**3-(num-den)*den**2)*lo*J**3>=6*q*den**3
            if i>=0:
                t,y,u,r=G[i]
                assert (y,u,r)==(m,v,k)
                assert (t-5*R//J**2)*hi**2*J**9>=-R*(q*hi**2*J**6+36*q**3)
    assert end==3456
    print('PASS direct substitution of all integer row bounds, grid knots',count)
if __name__=='__main__':verify()
