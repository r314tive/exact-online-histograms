"""Recheck the analytic argument with integers and rational arithmetic only."""
if not __debug__:raise SystemExit('enable assertions')
from fractions import Fraction as F
from itertools import permutations, combinations

V = tuple(range(4))
E = tuple(combinations(V,2))
D = tuple((i,) for i in V) + tuple(tuple(j for j in V if j!=i) for i in V) + E
# Each data point below is 8*x, x = 8*m. Marked profile numerators are 64*p.
A = (2,)*4+(18,)*4+(8,)*6
B = (4,2,2,2,12,24,24,24,12,12,12,6,6,6)
X = (3,2,2,2,13,16,19,14,10,7,12,6,9,6)
MA = ((2,20,20,22),(4,4,28,28),(6,6,6,46))
MB = ((4,20,20,20),(22,2,20,20),(52,4,4,4),(12,40,6,6),(6,6,26,26),(29,3,3,29))
MX = ((3,20,19,22),(22,2,19,21),(21,21,2,20),(23,20,19,2),
      (51,5,3,5),(7,48,3,6),(7,5,45,7),(6,5,3,50),(5,5,27,27),
      (4,29,3,28),(6,26,26,6),(29,3,3,29),(28,5,27,4),(29,29,3,3))

def relabel(x,p):
    return tuple(x[D.index(tuple(sorted(p[i] for i in e)))] for e in D)

def check_marks(x,marks,perms):
    covers=set()
    assert sum(x[:4]) < 16
    assert all(16*len(e)>a for e,a in zip(D,x))
    for p in perms:
        for t in marks:
            a = tuple(t[i] for i in p)
            assert all(v>0 for v in a) and sum(a)==64
            slack=[sum(a[i] for i in e)-k for e,k in zip(D,x)]
            assert min(slack)==0 and slack.count(0)==1
            covers.add(slack.index(0))
    assert covers==set(range(14))

def edge(i,j):
    return E.index(tuple(sorted((i,j))))

def check_box(x,L,H,M,good):
    assert len(M)==4 and len(L)==len(H)==6 and min(*L,*H)>=0
    for c,matrix in enumerate(M):
        assert len(matrix)==4
        for i,row in enumerate(matrix):
            assert all(v>=0 for v in row) and row[i]==0 and len(row)==4
            assert sum(row)==8*(i in good and i!=c)
            if c!=i:
                assert sum(row)-row[c]<=H[edge(i,c)]
                assert sum(r[i] for r in matrix)<=x[i]
        for j,(a,b) in enumerate(E):
            assert matrix[a][b]+matrix[b][a]<=L[j]
    for j,e in enumerate(E):
        assert L[j]+H[j]<=32 and L[j]+H[edge(*set(V).difference(e))]<=x[8+j]
    for i in V:
        for costs,star,tri in ((L,32+x[i],x[4+i]),(H,x[4+i],32+x[i])):
            assert sum(costs[j] for j,e in enumerate(E) if i in e)<=star
            assert sum(costs[j] for j,e in enumerate(E) if i not in e)<=tri

def matrix_at(h=None):
    out=[]
    for c in V:
        m=[]
        for i in V:
            k=6 if h is None or c==h else 8 if i==h else 4
            m.append(tuple(0 if i==j or i==c else k if j==c else (8-k)//2 for j in V))
        out.append(m)
    return out

Z=(0,0,0,0)
T=(
 (Z,(5,0,2,1),(5,2,0,1),Z),
 ((0,5,2,1),Z,(3,4,0,1),Z),
 ((0,2,5,1),(3,0,4,1),Z,Z),
 ((0,0,0,8),(0,0,2,6),(3,2,0,3),Z)
)
check_marks(A,MA,permutations(V))
check_marks(B,MB,(p for p in permutations(V) if p[0]==0))
check_marks(X,MX,[V])
check_box(A,[6]*6,[2]*6,matrix_at(),V)
check_box(B,[8,8,8,4,4,4],[2,2,2,4,4,4],matrix_at(0),V)
check_box(X,[5,5,8,4,6,3],[3,3,0,4,2,5],T,(0,1,2))
print('A, B1, X. All box inequalities and all 14 independent marks verified for each.')
def rank(rows):
    a=[list(map(F,row)) for row in rows]
    r=0
    for j in range(len(a[0])):
        k=next((k for k in range(r,len(a)) if a[k][j]),None)
        if k is None:continue
        a[r],a[k]=a[k],a[r]
        pivot=a[r][j]
        a[r]=[v/pivot for v in a[r]]
        for k in range(r+1,len(a)):
            t=a[k][j]
            a[k]=[v-t*w for v,w in zip(a[k],a[r])]
        r+=1
    return r
def dot(x,r):
    return sum(a*b for a,b in zip(x,r))
def standard(j):
    return tuple(int(k==j) for k in range(14))
def row(*idx):
    return tuple(idx.count(i) for i in range(14))
def v(i,j):
    return 8+edge(i,j)
def pair(i,j):
    return row(v(i,j),v(*set(V).difference((i,j))))
def width(i):
    return row(i,4+i)
def star(h,i):
    return row(*(j for j in V if j!=h),4+i,v(i,h))
def triangle(h):
    return row(*V,*V,h,4+h,4+h)
def tight(x,r,b):
    assert dot(x,r)==8*b
    return r
A12=[tight(A,star(i,j),4) for i,j in permutations(V,2)]
assert all(any(col) for col in zip(*A12))
B8=[]
for i in V:
    p=list(V)
    p[i],p[0]=p[0],p[i]
    y=relabel(B,p)
    B8.extend((tight(y,width(i),2),tight(y,triangle(i),6)))
assert rank(A12+B8)==14
print('Nonadaptive kernel. Rank 14 of 20 necessary rows.')
RA=A12+[tight(A,pair(0,j),2) for j in (1,2,3)]
RX=[tight(X,pair(0,j),2) for j in (2,1)]+[tight(X,width(i),2) for i in (3,0)]
RX+=[tight(X,star(3,i),4) for i in (0,1,2)]+[tight(X,triangle(3),6)]
RX+=[tight(X,row(3,4,v(0,1),v(0,2)),4),tight(X,row(0,0,1,1,3,7,v(2,3)),4)]
assert rank(RA)==rank(RX)==10
free=[v(0,3),v(1,2),v(1,3),v(2,3)]
assert rank(RX+[standard(t) for t in free])==14
assert [dot(X,star(h,0))-32 for h in (2,1)]==[-5,-2]
assert dot(X,triangle(0))-48==-1
print('X. Other triples strictly excluded with scaled deficits 5/8, 2/8, 1/8.')
print('A and X. Necessary rows on each transcript have rank 10.')
def tan_A(i):
    a=standard(i)[:4]
    b=tuple(-F(1,2)-t for t in a)
    c=tuple(a[j]+a[k]-F(1,2) for j,k in E)
    return (*a,*b,*c)
TA=[tan_A(i) for i in V]
TX=[standard(v(1,2)),(2,-2,-1,2,-2,1,1,-2,0,0,3,0,0,0)]
assert all(not dot(r,t) for r in RA for t in TA)
assert all(not dot(r,t) for r in RX for t in TX)
assert rank(TA+[relabel(d,p) for d in TX for p in permutations(V)])==14
print('A and relabeled X. Common first measurement space at depth 10 is trivial.')
