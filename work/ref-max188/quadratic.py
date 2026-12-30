"""One real quadratic with exact sharp q slope, using Q(sqrt(2))."""
from pathlib import Path
from math import isqrt, sqrt
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('strong.py'))).items()if not k.startswith('__')})
def roots(x):
    v=10**14
    y=Q(isqrt(int(v*v*x)),v)
    assert y*y<=x<(y+Q(1,v))**2
    return y
r,k,d0,e0=Q('6.67725'),Q(0),Q('.3681'),Q('.1597')
w=r+278
h,v,C,L,M,T0=params(r,k)
x0,y0=C/2+d0+e0/2,(L+r)/2-d0+e0/2
A2=C+6+roots(C*(C+12-x0))
B2=M+roots(M*(M-x0-y0))-A2
A4=roots(x0*C)
B4=roots(y0*(L+r))
assert 0<x0<C and 0<y0<L and x0+y0<M
assert min(A2,B2,A4,B4)>0
assert (A2-C-6)**2<=C*(C+12-x0)
assert (B2-L)**2<=L*(L-y0)
assert (A2+B2-M)**2<=M*(M-x0-y0)
assert A4*A4<=x0*C and B4*B4<=y0*(L+r)
# A real is (u,v) for u+v*sqrt(2). Avoid floating point in every check.
def sign(a):
    x,y=a
    if y<0:return -sign((-x,-y))
    if x>=0:return int(x>0 or y>0)
    return 1 if x*x<2*y*y else -1
def mul(z,a):return z*a[0],z*a[1]
def plus(*vv):return tuple(map(sum,zip(*vv,strict=True)))
def rat(x):return Q(x),Q()
def real(x):return float(x[0])+float(x[1])*sqrt(2)
K=(Q(2),Q(2))
def modes(q):
    s=1-q[3]
    X=plus(mul(1-s,K),rat(-s))
    t=mul(Q(1,2),plus(rat(1),mul(q[2]-q[4],X)))
    a=x0+q[2]*(-x0*(2-s)+2*A2*(1-s))+q[4]*(-x0*(2-s)-2*A4*(1-s)+s*C)
    b=y0+q[2]*(-y0*(2-s)+2*B2*(1-s))+q[4]*(-y0*(2-s)-2*B4*(1-s)+s*(L+r))
    H=q[1]+4*q[2]*q[3]
    G=q[2]*q[3]
    return (t,rat(a),rat(b),rat(H),rat(G))
def derivative(z,i):
    u,v=UV[z-1],UV[i-1]
    m={k:(u[k]+v[k])/2 for k in letters}
    return tuple(plus(mul(-3,a),mul(4,b),mul(-1,c)) for a,b,c in zip(modes(u),modes(m),modes(v),strict=True))
def transfer(z,i,j):
    return tuple(plus(a,mul(-1,b))for a,b in zip(derivative(z,i),derivative(z,j),strict=True))
def compare():
    target=mul(1/w,plus(mul(T0,K),rat(2*(A2+B2+A4+B4)+48)))
    print('r k C L M T w x y',*show([r,k,C,L,M,T0,w,x0,y0]))
    print('A2 B2 A4 B4',*show([A2,B2,A4,B4]))
    print('exact coefficients',*show(target),'decimal',real(target))
    for label,m,n,p in [('B188',1003,192,1099),('B189',1303,240,1423)]:
        previous=mul(Q(1,p),plus(mul(m,K),rat(n)))
        assert sign(plus(target,mul(-1,previous)))>0
        print(label,real(previous))
    assert sign(plus(target,rat(-Q('4.5899616'))))>0
    cols=columns(r,k)
    deriv={(z,i,j):transfer(z,i,j) for z in letters for i,j in combinations(letters,2)}
    hits=[]
    for l in weights:
        best=rat(0)
        scale0=(w if l==172 else weights[l])
        for c in A0:
            rows=[obs(col[l],c)for col in cols]
            changes=[sub(row,rows[0]) for row in rows[4:9]]
            keys=set().union(*rows)
            for (z,i,j),values in deriv.items():
                chord=sub(rows[i-1],rows[j-1])
                v={y:plus(rat(chord[y]),*(mul(row[y],coef)for row,coef in zip(changes,values,strict=True)))for y in keys}
                assert plus(*v.values())==rat(0)
                hit=mul(1/scale0,plus(*(a for a in v.values()if sign(a)>=0)))
                if sign(plus(hit,mul(-1,best)))>0:best=hit
                if hit==target:
                    hits.append((l,c,z,i,j))
                    assert {y for y,a in v.items()if sign(a)>0}=={'00003','00004','00013'}
        if l==168:assert sign(plus(best,rat(Q(7,270)),mul(-1,target)))<0
        assert sign(best)>0 and sign(plus(best,mul(-1,target)))<=0
        print(l,*show(best),real(best))
    assert hits==[(172,0,3,2,4)],hits
    print('equalities',hits)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    compare()
    print('PASS CPU seconds',time.process_time())
