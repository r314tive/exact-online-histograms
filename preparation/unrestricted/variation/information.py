"""New sharpness proof. All 14 fixed linear measurements are necessary.
Checks feasible level vectors at two interior points, independent of the
authors' projection, and 14 independent active normals. Read prose in
rank-note.md for their necessity and the local perturbation argument.
"""
from fractions import Fraction as Q
from itertools import permutations,combinations,product
from pathlib import Path
import runpy
if not __debug__:raise SystemExit('enable assertions')
I=(1,2,3,4); E=list(combinations(I,2))
sets=[(i,)for i in I]+[tuple(j for j in I if j!=i)for i in I]+E
def edge(i,j):return tuple(sorted((i,j)))
def opp(e):return tuple(i for i in I if i not in e)
def mult(vec):return [Q(i,4)for i in vec]
A=mult([1]*4+[9]*4+[4]*6)
B=mult([2,1,1,1,6,12,12,12,6,6,6,3,3,3])
pointsA=((2,20,20,22),(4,4,28,28),(6,6,6,46))
pointsB=((4,20,20,20),(22,2,20,20),(52,4,4,4),(12,40,6,6),(6,6,26,26),(29,3,3,29))
def witness(m,h):
    S=pointsA if h==0 else pointsB
    pts=set()
    for p in S:
        for sigma in permutations(I):
            if h and sigma[0]!=h:continue
            pp=[0]*4
            for i,j in enumerate(sigma):pp[j-1]=p[i]
            pts.add(tuple(pp))
    marks={}
    for p in pts:
        assert sum(p)==64 and min(p)>0
        diff=[sum(p[i-1]for i in e)-8*x for e,x in zip(sets,m,strict=True)]
        assert min(diff)==0 and diff.count(0)==1 and min(x for x in diff if x)>0
        marks[diff.index(0)]=p
    assert len(marks)==14
    return [marks[k]for k in range(14)]
def primal(m,h):
    u=dict(zip(I,m[:4]));w=dict(zip(I,m[4:8]));v=dict(zip(E,m[8:]))
    assert sum(u.values())<2
    def z(i,j,c):
        assert i!=j
        if c==i:return Q(0)
        if not h or c==h:return Q(3,4)if c==j else Q(1,8)
        if i==h:return Q(c==j)
        return Q(1,2)if c==j else Q(1,4)
    L={e:Q(3,4)if not h else Q(1)if h in e else Q(1,2)for e in E}
    H={e:Q(1,4)if not h or h in e else Q(1,2) for e in E}
    for i,c in product(I,repeat=2):
        assert sum(z(i,j,c)for j in I if j!=i)==int(i!=c)
        if c!=i:
            assert 1-z(i,c,c)<=H[edge(i,c)]
            assert sum(z(j,i,c)for j in I if j not in (i,c))<=u[i]
        for j in I:
            if i!=j:assert 0<=z(i,j,c)<=L[edge(i,j)]-z(j,i,c)
    for e in E:assert L[e]+H[e]<=4 and L[e]+H[opp(e)]<=v[e]
    for i in I:
        for f,condition,bound in [(L,True,4+u[i]),(L,False,w[i]),(H,True,w[i]),(H,False,4+u[i])]:
            assert sum(f[e]for e in E if (i in e)==condition)<=bound
    print('PASS direct 4-quarter feasible Z,L,H, base',h)
def normals(m,h):
    def row(coeff,rhs):
        a=[Q(x)for x in coeff]
        assert len(a)==14 and sum(x*y for x,y in zip(a,m))==rhs
        return a
    if not h:
        for i,j in permutations(I,2):
            yield row([int(k!=i)for k in I]+[int(k==j)for k in I]+[int(e==edge(i,j))for e in E],4)
    else:
        yield row([int(i==h)for i in I]*2+[0]*6,2)
        yield row([2+int(i==h)for i in I]+[2*int(i==h)for i in I]+[0]*6,6)
rows=[]
for h in (0,*I):
    m=A.copy() if not h else [B[sets.index(tuple(sorted((1 if j==h else h if j==1 else j)for j in e)))]for e in sets]
    P=witness(m,h)
    primal(m,h)
    rows.extend(normals(m,h))
    if not h:base=P
    assert all(8*x<16*len(e) for x,e in zip(m,sets))
    for r,p in enumerate(P):
        assert min(p)>=2
        for k,e in enumerate(sets):
            if k!=r:assert sum(p[i-1] for i in e)-8*m[k]>=1
    # Any simultaneous changes < 1/128 in unscaled data are then possible:
    # a transfer changes any other subset sum by < 1/128.
    print('PASS 14 two-sided margins',h)
assert len(rows)==20

def rank(A):
 basis={}
 for r in A:
    a=list(map(Q,r))
    for j in sorted(basis):
        if a[j]:a=[x-a[j]*y for x,y in zip(a,basis[j])]
    if any(a):
        j=next(h for h,x in enumerate(a)if x)
        basis[j]=[x/a[j]for x in a]
 return len(basis)

assert rank(rows)==14
print('PASS fixed linear measurements, rank 14 from five centers')
atA=list(normals(A,0))
for i,j in [(1,2),(1,3),(1,4)]:
    a=[Q(len(set(e)&{i,j})!=1) for e in E]
    assert sum(x*y for x,y in zip(a,A[8:]))==2
    atA.append([Q(0)]*8+a)
assert rank(atA)==10
print('PASS adaptive scalar linear combinations at A, necessary rank 10')
env=runpy.run_path(str(Path(__file__).with_name('envelope.py')))
def cost(P):
    arg=[(p,env['bar'])for p in P]
    return env['check'](arg,env['certificate'](arg))[0]
def extrema(P):
    return [min(sum(p[i-1]for i in e)for p in P) for e in sets]
P=[tuple(Q(i,64) for i in p)for p in base]
assert cost(P)==8
for k,e in enumerate(sets):
    x=list(P[k]);x[e[0]-1]-=Q(1,128);x[next(i-1 for i in I if i not in e)]+=Q(1,128)
    P2=P+[tuple(x)]
    assert extrema(P2)==[t/8-Q(int(j==k),128) for j,t in enumerate(A)]
    assert cost(P2)==(9 if k<4 else 10)
print('PASS 14 strict one-sided perturbations: four prices 9, ten prices 10')
