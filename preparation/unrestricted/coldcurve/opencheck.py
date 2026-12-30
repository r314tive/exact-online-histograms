"""Finite exact constants for the open witnesses in frontier.tex."""
from fractions import Fraction as Q
from itertools import combinations as choose
import platform,os,sys
if not __debug__: raise RuntimeError('Assertions required')
print(platform.platform(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
I=(1,2,3,4)
f=lambda p,i:p[i-1]
g=lambda p,i,j:f(p,i)+f(p,j)
vec=lambda *x:tuple(Q(i,sum(x))for i in x)
A=lambda i,j:vec(*(1 if k in (i,j)else 4 for k in I))
Z=lambda j:vec(*(int(i!=j)for i in I))
d0=vec(1,1,1,1)
eps=Q(1,1000)
cases=[(10,[vec(0,0,1,1),Z(3),Z(4)],vec(2,2,3,3),{(1,2)}),
       (11,[A(1,2),A(1,3),Z(2),Z(3),Z(4)],d0,{(1,2),(1,3)}),
       (12,[A(1,2),A(3,4),*map(Z,I)],d0,{(1,2),(3,4)})]
for b,E,d,bad in cases:
    H=E+[d]
    for i,j in choose(I,2):
        rho=min(g(x,i,j)for x in H)+sum(min(f(x,k)for x in H)for k in I if k not in (i,j))
        if (i,j) in bad:assert rho<Q(1,4) and g(d,i,j)-2*eps>Q(1,4)
        else:assert rho>=Q(1,3) and rho-4*eps>Q(1,4)
    if b==10:
        for p in H:
            assert min(a+b0 for a,b0 in choose((g(p,1,2),p[2],p[3]),2))>=Q(1,3)
        assert Q(1,3)-3*eps>Q(1,4)
        assert min(d[2:])-eps>Q(1,4)
        print('PASS b=10 lower bounds',Q(1,3)-3*eps,min(d[2:])-eps)
        continue
    for p in H:
        assert all(g(p,i,j)>=Q(1,5)for i,j in choose(I,2))
    t=Q(1,4)-(Q(1,5)-2*eps)
    assert t==Q(52,1000) and 2*t<Q(1,5)-2*eps and min(d)-eps>t
    for i,j in bad:
        assert all(g(p,i,j)>=Q(1,3)for p in H if p!=A(i,j))
        for k in set(I)-{i,j}:assert all(f(p,k)>=Q(1,10)for p in H if p!=Z(k))
    pweight=(Q(1,3)-Q(1,4)-2*eps)/(Q(1,3)-Q(1,5))
    sweight=1-10*(t+eps)
    assert pweight==Q(61,100) and sweight==Q(47,100)
    assert 2*pweight>1 and pweight+sweight>1
    print('PASS b='+str(b),'singleton threshold',t,'pair threshold',Q(1,4),'weight lower bounds',pweight,sweight)
print('PASS strict open hull gap and q support exclusion, radius',eps)
