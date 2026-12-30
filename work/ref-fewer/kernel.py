from itertools import product,combinations
from fractions import Fraction as Q
from math import gcd,lcm
from collections import Counter
P=tuple(product((-1,0,1), repeat=3))
mons=sorted([m for m in product(range(3),repeat=3) if sum(m)<=3],key=lambda m:(sum(m),m))
def evalm(p):
    x,y,z=p
    return [x**a*y**b*z**c for a,b,c in mons]
def evalh(p):
    x,y,z=p
    return x*y*(y+1)+y*z*(z+1)+z*x*(x+1)+2*x*y*z
def times(A,x):
    return [sum(a*b for a,b in zip(row,x))for row in A]
def rref(A):
    A=[list(map(Q,v)) for v in A]
    n,m=len(A),len(A[0])
    piv=[]
    for j in range(m):
        k=len(piv)
        donor=next((x for x in range(k,n) if A[x][j]),None)
        if donor is None:continue
        A[k],A[donor]=A[donor],A[k]
        factor=A[k][j]
        A[k]=[x/factor for x in A[k]]
        for x in range(n):
            if x!=k and A[x][j]:
                c=A[x][j]
                A[x]=[u-c*v for u,v in zip(A[x],A[k])]
        piv.append(j)
    return A,piv
def prim(x):
    k=lcm(*(c.denominator for c in x))
    y=[int(v*k) for v in x]
    g=gcd(*y)
    return [v//(g or 1) for v in y]
def ker(A):
    R,piv=rref(A)
    return [prim([int(i==j) if i not in piv else -R[piv.index(i)][j] for i in range(len(R[0]))]) for j in range(len(R[0])) if j not in piv]
def letter(p):
    return ''.join({-1:'-',0:'0',1:'+'}[i] for i in p)
def spell(h):
    return ' '.join(('%+d'%v)+''.join(s*k for k,s in zip(m,'xyz')) for m,v in zip(mons,h)if v)
E=list(map(evalm,P))
H=list(map(evalh,P))
S=[i for i,v in enumerate(H) if not v]
D0=sorted({min(P[t],P[t][1:]+P[t][:1],P[t][2:]+P[t][:2]) for t in S})
if __name__=='__main__':
    print(S,D0)
    for p0 in D0:
        t=P.index(p0)
        K=ker([E[i]for i in S if i!=t])
        h2=next(k for k in K if times([E[t]],k)[0])
        F=times(E,h2)
        print(letter(p0),t,spell(h2))
        for j in range(3):
            off=3**(2-j)
            print('xyz'[j], [(letter(p), (H[i],F[i]),(H[i+off],F[i+off]))for i,p in enumerate(P) if p[j]!=1 and (H[i] or F[i]) and (H[i+off] or F[i+off])])
