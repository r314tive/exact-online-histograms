"""Jacobian rank over a prime field as sufficient obstruction to two equations."""
import runpy
from collections import Counter
import itertools
from hashlib import sha256
from pathlib import Path
assert __debug__
V=runpy.run_path('verify.py')
pts=sorted(V['S'])
T=sorted(t for t in itertools.product(range(4),repeat=3) if sum(t)<=3)
D=[t for t in T if max(t)<3]
p=101
def pow3(q,t):
    return q[0]**t[0]*q[1]**t[1]*q[2]**t[2]
def deriv(q,n,i):
    a=list(n)
    if a[i]==0:return 0
    a[i]-=1
    return n[i]*pow3(q,a)
def dual(A):
    A=[row+[int(i==j)for j in range(len(A))] for i,row in enumerate(A)]
    m=len(A);n=len(A[0])-m
    j=0;P=[]
    for i in range(m):
        while j<n:
            k=next((k for k in range(i,m) if A[k][j]%p),None)
            if k is not None:break
            j+=1
        assert j<n
        P.append(j)
        A[i],A[k]=A[k],A[i]
        t=pow(A[i][j],-1,p)
        A[i]=[x*t%p for x in A[i]]
        for k in range(m):
            if k==i:continue
            u=A[k][j]
            A[k]=[(x-u*y)%p for x,y in zip(A[k],A[i])]
        j+=1
    L=[[0]*n for _ in range(m)]
    for i,k in enumerate(P):
        for j in range(m):L[j][k]=A[i][n+j]
    return L
L=dual([[pow3(v,t) for t in T]for v in pts])
def coeff(fun,t):
    return int(sum(t)==3 and max(t)==3 and t[fun]==3)-int(sum(t)==1 and t[fun]==1)
K=[[coeff(j,t)for t in T]for j in range(3)]
K.append([int(t in ((1,1,0),(0,1,1),(1,0,1),(1,2,0),(0,1,2),(2,0,1)))+2*int(t==(1,1,1)) for t in T])
K+=L
for i,f in enumerate(K):
    for j,q in enumerate(pts):
        assert sum(c*pow3(q,t)for c,t in zip(f,T))%p==int(i==4+j)
assert V['rankmod'](K)==20
def ranklist(n):
    rows=[]
    for q in pts:
        D=[[sum(c*deriv(q,t,i)for t,c in zip(T,f))%p for f in K]for i in range(3)]
        rows.append([{(a,b):(x[a]*y[b]-x[b]*y[a])%p for a,b in itertools.combinations(range(20),2)}
                        for x,y in itertools.combinations(D,2)])
    def rotate(t):
        return tuple(sorted(pts.index(pts[i][1:]+pts[i][:1])for i in t))
    out=Counter()
    for omitted in itertools.combinations(range(16),16-n):
        U={omitted,rotate(omitted),rotate(rotate(omitted))}
        if min(U)!=omitted:continue
        M=list(range(4))+[4+i for i in omitted]
        cols=list(itertools.combinations(M,2))
        A=[[row[c]for c in cols]for j,T0 in enumerate(rows)if j not in omitted for row in T0]
        d=len(cols)-V['rankmod'](A)
        out[d]+=len(U)
    print(n,'points. Dimension of surviving exterior-square kernel mod 101 by count',sorted(out.items()),flush=True)
    return out
if __name__=='__main__':
    print('SHA256',sha256(Path('wedge.py').read_bytes()).hexdigest())
    for n in (15,14,13,12):ranklist(n)
