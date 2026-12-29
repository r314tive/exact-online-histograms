"""Independent rational endpoint checks for the excess inequalities, in addition to its proof."""
from fractions import Fraction as Q
from math import comb
from platform import platform, python_version

def verify(k):
    C2=comb(k+2,k); C3=comb(k+3,k)
    b=Q(3,k+3)
    for u in [Q(0),Q(1,8*(k+3)),Q(1,4*(k+3))]:
        eps=u/C3
        L=Q(1,k+1)-Q(2,C2)-2*eps
        s=Q(3,C2)-eps
        assert L>0 and s>0
        assert C3*L*s==Q((k-2)*(k+3),(k+1)*(k+2))*(1-12*u/((k-2)*(k+3)))*(1-u/(k+3))
        assert C3*L*s>=Q(3,10)*Q(11,12)*Q(143,144)>Q(1,4)
        r=Q(3,C3)/s
        general=r*(Q(1,C3)+eps)/(Q(3,C3)-eps)
        special=(Q(1,C3)+eps)/(Q(2,C2)-eps)
        ratio=(1+u)/((1-u/3)*(1-u/(k+3)))
        assert max(r/b,general/(b/3),special/(b/2))==ratio<=1+2*u
        expr=(1+2*u)*(1-b/2)+4*u
        assert r+(k-3)*general+special+eps/(L*s)<=expr<1
        if u==Q(1,4*(k+3)):
            assert 1-expr==Q(3,4*(k+3)**2)
    if k in (3,4,5,10,100,1000):
        print("PASS K",k,"epsilon endpoint",eps,"upper gap",1-expr)
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    print(platform(),python_version())
    for k in range(3,1001): verify(k)
    print("PASS all 998 integer K from 3 to 1000")
