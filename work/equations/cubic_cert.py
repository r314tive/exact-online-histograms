"""Cubic counting-grid direction test. All arithmetic is rational."""
from pathlib import Path
from fractions import Fraction as Q
import runpy
tools=runpy.run_path(str(Path(__file__).with_name('subsets.py')))
val,interp,trim,scaled,rem=(tools[k] for k in ('val','interp','trim','scaled','rem'))
if not __debug__:raise SystemExit('enable assertions')
def g(x):return x*(x-1)*(x-2)
def sign_changes(seq,u):
    v=[val(f,u) for f in seq]
    signs=[x>0 for x in v if x]
    return sum(a!=b for a,b in zip(signs,signs[1:]))
def no_other_root(f,l,r):
    assert f and l<0<r
    while f[0]==0:f=f[1:]
    if len(f)==1:return True
    assert val(f,l) and val(f,r)
    seq=[f,scaled([j*x for j,x in enumerate(f)if j])]
    while t:=scaled([-x for x in rem(*seq[-2:])]):seq.append(t)
    return sign_changes(seq,l)==sign_changes(seq,r)

def test(n,b):
    assert 0<6*b and 27*(6*b)**2<4
    def equal(y):
        return g(y)+b*g(3-n*y)
    if not no_other_root(interp([equal(q) for q in range(4)]),Q(-1),Q(4,n)):
        return 'equal'
    p0,t=0,577350
    while p0+1<t:
        i=(p0+t)//2
        w=Q(i,10**6)
        if w-w**3>6*b:t=i
        else:p0=i
    left=-Q(t,10**6)
    right=Q(577351,10**6)
    assert 3*left**2<1<3*right**2
    assert left**3-left>6*b
    count=0
    for j in range(n+1):
        for i in range(1+(n-j)//2):
            k=n-i-j
            C=Q(i-k,2)
            def elim(z):
                h=4-3*z*z
                A=2-n+Q(n-3*j,2)*z
                P=b*(A**3+3*A*C*C*h-A)+z**3-z
                R=b*C*(3*A*A+C*C*h-1)
                return P**2-h*R**2
            f=interp([elim(z) for z in range(7)])
            if not no_other_root(f,left,right):return i,j,k
            count+=1
    return count

if __name__=='__main__':
    for n in range(11,33):
        b=Q(4,125) if n==11 else (Q(1,10*n) if n<=29 else Q(88,1000*n))
        got=test(n,b)
        assert got==(n+2)**2//4,(n,b,got)
        print('PASS missed direction',n,b,got,'classes',flush=True)
    assert not isinstance(test(10,Q(1,100)),int)
    print('PASS rejected extension to n=10')
