"""Finite exact checks. The universal and continuous statements require the written arguments."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
import sys
import platform
from time import monotonic

START=monotonic()
print(sys.version.replace("\n"," "),platform.system(),platform.machine(),flush=True)
def binom(x,d):
    if isinstance(x,int) and x>=0: return comb(x,d)
    return prod(F(x-i,i+1) for i in range(d))
def rank_mod(A,p=65537):
    """A full row rank over this field proves full row rank over Q for integral A."""
    rank=0
    for j in range(len(A[0])):
        for q in range(rank,len(A)):
            if A[q][j]%p:break
        else:continue
        row=A[q]
        A[rank],A[q]=A[q],A[rank]
        inv=pow(row[j],-1,p)
        for q in range(rank+1,len(A)):
            a=A[q]; w=(a[j]*inv)%p
            if w:
                for h in range(j,len(a)):a[h]=(a[h]-w*row[h])%p
        rank+=1
        if rank==len(A):break
    return rank
def indices(n,d):
    if n==0:
        yield ();return
    for a in range(d+1):
        for b in indices(n-1,d-a):yield (a,)+b
def checkrank(nodes,D):
    n=len(nodes[0]); N=comb(n+D,n)-n-1
    assert len(nodes)==N and len(set(nodes))==N
    if N>185:return 0
    basis=list(indices(n,D))
    matrix=[[prod(x**i for x,i in zip(v,f)) for f in basis] for v in nodes]
    assert rank_mod(matrix)==N
    return 1
def sigma_roots(v):
    return sum(v)

def common_grid():
    total=0
    for D in list(range(3,30))+[38,66,100]:
        m=D-3
        for variant in ("draft","positive"):
            K=8 if D==4 else 7
            roots=[0]+[(-25*(m+j) if variant=="draft" else K+j) for j in range(1,m+1)]+[5,3]
            for j in sorted(set([0,1,m//2,m,m+1,m+2])):
                x=roots[j]; C=[F(1)]
                for l in range(1,D):C.append(C[-1]*(1-F(x,roots[l])))
                values={}
                for s in list(range(0,D+9))+[2*D,10*D+17,10**5+D]:
                    if not j: v=(-1)**D*binom(s-1,D)
                    else:v=sum(C[l]*(-1)**(D-l)*comb(s,D-l) for l in range(j))
                    assert bool(v) == (s+j>D or s+j==0), (D,variant,j,s,v)
                    total+=1;values[s]=v
                if x==5:assert values[3]==-C[m]<0
                if x==3:assert values[3]==C[m]/5>0 and values[4]<0
                if variant=="positive" and D>=6 and not D%2 and x in (3,5):
                    W=(D+2)*(D+3)*(D+4)*(D+6)
                    A=F(7*(D-2)*(D**3+17*D**2+84*D-72),2*W)
                    B=F(7*(D*D*(D*D-21*D+128)+324*D+144),4*W)
                    assert values[D+1]==(A if x==5 else B)
    print("draft and positive-axis variants: exact sampled (D,j,s)",total,flush=True)
def bool_original():
    rows=[[],[],[]]
    def bits(k):return [(k>>i)&1 for i in range(4,-1,-1)]
    def H(w):
        a,b,c,d,e=w
        return -a*b+2*a*d+b*c+b*e-c*d-c*e-d*e
    def L(w):
        a,b,c,d,e=w
        return 3-2*(a+c+d)
    for k in range(32):
        h,l=H(bits(k)),L(bits(k))
        if h%l==0 and -h//l>=0:rows[-h//l].append(k)
    assert rows==[[0,1,2,4,8,10,11,14,16,17,20,25,28,29,31],[3,5,19,24,26,27],[18]]
    assert max(sum(bits(i))+j for j,row in enumerate(rows) for i in row)==5
    assert [max(sum(bits(i^22)) for i in row) for row in rows]==[4,3,1]
    for v,w in [(3,19),(5,13),(19,23),(13,15),(22,23),(6,22),(24,26)]:
        assert H(bits(v))*H(bits(w))<0
    assert H(bits(22))*(H(bits(22))+L(bits(22)))<0
    for n in range(5,11):
        nodes=[tuple(bits(k))+y for j,row in enumerate(rows) for k in row for y in product((0,1),repeat=n-5) if sum(y)==j]
        assert checkrank(nodes,2)
    assert 9**2*2<13**2
    print("original Boolean table, all signed edges and ranks n=5..10: PASS",flush=True)
def boolean_new():
    E=[(i,(i+1)%5) for i in range(5)]
    def f(x):return (sum(x)-1)*(sum(x)-2)-sum(x[i]*x[j] for i,j in E)
    for n in range(5,14):
        nodes=[v for v in product((0,1),repeat=n) if not f(v)]
        assert checkrank(nodes,2)
        assert max(map(sum,nodes))==3
        for k in range(n):
            i=(k+2)%5 if k<5 else 0
            j=(i+1)%5
            v=[0]*n;v[i]=v[j]=1
            assert f(v)==-1
            v[k]=1;assert f(v)==1
    # Polynomial identity (1) recovered by exact interpolation at 3^5 points.
    for r in product([F(),F(1,2),F(1)],repeat=5):
        o=[(1-u)/2 for u in r]
        p=o[:]; p[0]+=r[0]; p[1]+=r[1]; d=r[0]+r[1]
        assert f(p)-f(o)==d*(2*sum(o)+d-4)+(r[0]*r[4]+r[1]*r[2])/2
    print("new Boolean cycle, exhaustive grid ranks n=5..13, identity: PASS",flush=True)

def cyclic(n,D,core=0):
    m=core or n
    def p(i,v):
        a,b,c=v[i],v[(i+1)%m],v[(i+2)%m]
        if D==3:return comb(a,2)*b
        if D==4:return comb(a,2)*b*c
        return comb(a,D-2)*comb(b,2)
    def h(v):
        return (D-1)*((-1)**D if not sum(v) else comb(sum(v)-1,D))-sum(p(i,v) for i in range(m))
    def unit(v,j):return tuple(t+(l==j) for l,t in enumerate(v))
    A=[];B=[]
    for i in range(m):
        j=(i+1)%m;l=(i+2)%m
        a=[0]*n
        a[i]=2 if D<=4 else D-2
        a[j]=1 if D<=4 else 2
        if D==4:a[l]=1
        a=tuple(a)
        b=unit(a,j if D==3 else i)
        z=unit(a,l if D==3 else j)
        assert h(a)==-1 and h(z)>0
        assert h(b)==0
        assert [p(r,b) for r in range(m)]==[(D-1)*(i==r) for r in range(m)]
        A.append(a);B.append(b)
        if D>=5 and n>=3:
            aux=[0]*n;aux[i]=D-1;aux[j]=aux[l]=1
            assert h(aux)==D-1
    N=comb(n+D,n)-n-1
    expected=[v for v in indices(n,D) if 0<sum(v) and max(v)<D and v not in A]+B
    assert len(expected)==N and max(map(sum,expected))==D+1
    observed=[v for v in product(range(D),repeat=n) if not h(v)]
    assert set(observed)==set(expected),(n,D,core)
    return D**n,checkrank(observed,D)
def cyclic_suite():
    count=ranks=grids=0
    for D,lo,hi in [(3,3,9),(4,4,7),(5,3,6),(6,2,5),(7,2,5),(8,2,4),(9,2,4),(10,2,4),(11,2,4),(12,2,4),(13,2,3),(20,2,3),(37,2,2)]:
        for n in range(lo,hi+1):
            for core in ([0,3] if D==3 and n>3 else [0]):
                v,r=cyclic(n,D,core)
                grids+=1;count+=v;ranks+=r
    print("cyclic exchange",grids,"grids,",count,"nodes scanned,",ranks,"full-rank minors modulo 65537",flush=True)
def special_34():
    A={(0,1,3),(0,3,1),(1,1,2),(1,2,1)}
    B={(0,2,3),(0,3,2),(1,1,3),(1,3,1)}
    def h(x,y,z):
        return 6*(comb(x+y+z-1,4) if x+y+z else 1)-3*y*comb(z,3)-3*z*comb(y,3)-x*y*comb(z,2)-x*z*comb(y,2)
    nodes=[v for v in product(range(4),repeat=3) if h(*v)==0]
    assert set(nodes)==({v for v in product(range(4),repeat=3) if 1<=sum(v)<=4}-A)|B
    assert checkrank(nodes,4)
    assert [h(*v) for v in [(1,1,2),(1,2,1),(2,1,2),(1,2,2)]]==[-1,-1,4,2]
    print("exceptional (3,4) exchange exhaustive rank, signs: PASS",flush=True)
def constants():
    def g(D,x):return abs(prod(x-i for i in range(D)))
    B6=g(6,F(5,2));assert B6==F(225,64)
    assert g(6,F(5,4))==F(17325,4096)>B6
    assert g(6,F(3,2))==F(315,64)>B6
    assert F(1)+F(5,16)+F(5,16)**2/2/(1-F(5,48))<F(11,8)
    six=F(229,64)+F(8,45)+F(31,7680)+F(16,60)*F(31,60)*F(11,4)
    assert six<F(25,6)
    assert F(11,20)*(1-F(54,100)**2)*(4-F(54,100)**2)<F(3,2)
    assert g(5,F(3,40))>F(3,2) and g(5,F(29,9))>F(3,2)
    five=F(3,2)*binom(2+F(11,20),2)+binom(2-F(11,20),2)+2*F(3,8)*F(3,40)*F(18,5)+2*F(2,5)*F(43,80)*F(3,40)+F(3,8)*F(43,80)*F(25,19)
    assert five<F(19,5)
    assert g(4,F(1,8))>g(4,F(3,2))==F(9,16)
    assert F(135,64)+F(9,32)+F(3,128)+F(45,256)+F(243,320)<F(7,2)
    w=F(1,2)
    four=F(13,16)-F(3,4)*w-F(1,8)*w*w-F(5,4)*w**3-F(3,8)*w**4
    assert four>0
    assert F(5,4)+F(1,42)+F(1,12)+F(1,24)<F(3,2)
    assert binom(F(7,2),3)==F(35,16)
    assert F(9,4)-F(5,6)>0 and (F(9,4)-F(5,6))**2>3*(F(1,2)+F(1,7))**2
    print("one-unit margins: D>=6",F(25,6)-six,"D=5",F(19,5)-five,"D=4",four,"D=3 constants PASS")
if __name__=="__main__":
    assert __debug__
    common_grid()
    bool_original()
    boolean_new()
    cyclic_suite()
    special_34()
    constants()
    print("PASS. Universal assertions use the mathematical proofs. Elapsed seconds",round(monotonic()-START,3))
