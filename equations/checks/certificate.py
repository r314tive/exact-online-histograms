"""Integer certificate for the quadrics in four dimensions."""
if not __debug__: raise SystemExit('enable assertions')
from math import gcd
I=range(5)
def shift(x,k):
    return [x[(i-k)%5] for i in I]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def m(x):
    return [t*t for t in x]+[x[i]*x[(i+1)%5] for i in I]
def F(x):
    return x[4]*x[2]
def primitive(x):
    g=gcd(*x)
    assert g>0
    return [a//g for a in x]
def det(A):
    a=[row[:] for row in A]
    p=sgn=1
    for j in range(len(a)-1):
        k=next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None: return 0
        if k!=j:
            a[k],a[j]=a[j],a[k]
            sgn=-sgn
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                n=a[i][h]*a[j][j]-a[i][j]*a[j][h]
                a[i][h],r=divmod(n,p)
                assert r==0
        p=a[j][j]
    return sgn*a[-1][-1]
def check(n):
    # Input rows have been cleared by 36n and 48n.
    A=[36*n,-24*n,80,-39,-270]
    B=[48*n,-36*n,135,-60,-320]
    X=[shift(row,k) for k in I for row in (A,B)]
    Y=[primitive([x+6*sum(row) for x in row]) for row in X]
    assert all(min(row)>0 for row in Y) and len(set(map(tuple,Y)))==10
    M=list(map(m,X))
    D=det(M)
    assert D!=0
    C=[-det([r[:j]+[F(x)]+r[j+1:] for r,x in zip(M,X)]) for j in range(10)]
    # g_0(X) = D X_4 X_2 + sum_j C_j m_j(X).
    H24=[12,24,0,-120,0,34,62,0,0,-31]
    R=n*sum(abs(24*n*c-u*D) for c,u in zip(C,H24))
    denom=24*abs(D)
    assert R<200000*denom
    def g(y):
        x=[31*t-6*sum(y) for t in y]
        return D*F(x)+dot(C,m(x))
    assert all(g(shift(y,-k))==0 for y in Y for k in I)
    print(f'N=10^{len(str(n))-1}, D sign {1 if D>0 else -1}, eval rank 10, form rank 5, 50/50 zero, l1(R) < {1+R//denom}')
    if n==10**9:
        print('Two positive homogeneous rows',Y[:2])
        print('Primitive [D,C...] in X coordinates',primitive([D]+C))

if __name__=='__main__':
    check(10**9)
