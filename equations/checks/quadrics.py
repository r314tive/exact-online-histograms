"""Exact ranks of the quadrics on the five perturbed lines at N=10**9."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod
import platform, sys


def eliminate(rows):
    a=[[Q(x) for x in row] for row in rows]
    r=0
    det=1
    for j in range(len(a[0])):
        k=next((k for k in range(r,len(a)) if a[k][j]),None)
        if k is None: continue
        if k!=r:
            a[r],a[k]=a[k],a[r]
            det=-det
        v=a[r][j]
        det*=v
        a[r]=[x/v for x in a[r]]
        for k in range(len(a)):
            if k!=r and a[k][j]:
                c=a[k][j]
                a[k]=[x-c*y for x,y in zip(a[k],a[r])]
        r+=1
        if r==len(a): break
    return r,det,a


N=10**9
initial=[(36*N,-24*N,80,-39,-270),(48*N,-36*N,135,-60,-320)]
X=[v[-j:]+v[:-j] for j in range(5) for v in initial]
assert all(sum(v)>0 for v in X)
m=[(j,j) for j in range(5)]+[(j,(j+1)%5) for j in range(5)]
F=[((j-1)%5,(j+2)%5) for j in range(5)]
E=[[x[i]*x[j] for i,j in m+F] for x in X]
r,det,_=eliminate([row[:10] for row in E])
assert r==10 and det.denominator==1 and det.numerator%13==5
r,_,red=eliminate(E)
assert r==10
V=[]
for j in range(5):
    q={F[j]:Q(1)}
    q.update({m[i]:-red[i][10+j] for i in range(10)})
    assert all(sum(a*x[h]*x[k] for (h,k),a in q.items())==0 for x in X)
    V.append(q)
W=list(combinations_with_replacement(range(5),3))
rows=[]
for q in V:
    for i in range(5):
        row={tuple(sorted((i,h,k))):a for (h,k),a in q.items()}
        rows.append([row.get(w,0) for w in W])
assert len(rows)==25 and len(W)==35
rank=eliminate(rows)[0]
assert rank==25
print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0])
print('N',N,'det M mod 13',det.numerator%13,'evaluation rank over Q',r)
print('product matrix',len(rows),'x',len(W),'rank over Q',rank,'defect',len(W)-r-rank)
