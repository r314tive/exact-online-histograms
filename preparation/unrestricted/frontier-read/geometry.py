"""Independent finite checks for the interval reduction, slopes and sharp examples."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import lcm
from random import Random
from collections import Counter
import sys, platform
print(platform.system(),platform.release(),platform.machine(),sys.version)
I=(0,1,2,3)
E=tuple(combinations(I,2))
def rem(*v):return tuple(j for j in I if j not in v)
def edge(i,j):return (min(i,j),max(i,j))
def moments(points):
    assert points and all(sum(p)==1 and min(p)>=0 for p in points)
    lo=[min(p[i] for p in points) for i in I]
    w=[1-max(p[i] for p in points) for i in I]
    m={e:min(sum(p[t] for t in e) for p in points) for e in E}
    return lo,w,m
def interval(data,i):
    lo,w,m=data
    u=[8*r for r in lo];w=[8*r for r in w]
    A,B,C,T={},{},{},{}
    for j in rem(i):
        k,l=rem(i,j)
        A[j]=max(0,1-u[k]-u[l]);B[j]=min(1,8*m[edge(i,j)])
        C[j]=max(0,1-u[j]);T[j]=w[j]
    Klo=max(1,3-w[i],sum(A.values()),Q(sum(C.values()),2))
    Khi=min(sum(B.values()),Q(sum(T.values()),2))
    for j in rem(i):
        k,l=rem(i,j)
        if A[j]>B[j] or C[j]>T[j] or A[k]+A[l]>T[j] or B[k]+B[l]<C[j]: return False
        Klo=max(Klo,A[j]+C[j],C[k]+C[l]-B[j])
        Khi=min(Khi,B[j]+T[j],T[k]+T[l]-A[j])
    return Klo<=Khi
idx=(0,1,2)
normals=tuple(a for a in product((0,1),repeat=3) if any(a))
def cross(a,b):return tuple(a[(j+1)%3]*b[(j+2)%3]-b[(j+1)%3]*a[(j+2)%3] for j in idx)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def systems():
    for k in combinations(range(7),3):
        a,b,c=(normals[j] for j in k)
        det=dot(a,cross(b,c))
        if det:
            inv=tuple(zip(cross(b,c),cross(c,a),cross(a,b)))
            yield k,det,inv
systems=tuple(systems())
def raw(data,i):
    # Test the original common-row and edge cuts on each candidate vertex.
    # Enumerate intersections of three independent boundary planes, no K elimination.
    lo,w,m=data
    d=lcm(*(x.denominator for x in lo+w+list(m.values())))
    u=[int(8*d*x) for x in lo];t=[int(8*d*x) for x in w];v={e:int(8*d*x) for e,x in m.items()}
    J=rem(i)
    bounds=[]
    for a in normals:
        g=[j for j,y in zip(J,a) if y]
        if len(g)==1:
            j,=g;k,l=rem(i,j)
            bounds.append((max(0,d-u[k]-u[l],d-v[edge(k,l)],d-t[j]),min(d,v[edge(i,j)])))
        if len(g)==2:
            j,=rem(i,*g)
            bounds.append((max(0,d-u[j]),t[j]))
        if len(g)==3: bounds.append((max(d,3*d-t[i]),3*d))
    if any(x>y for x,y in bounds):return False
    for pos,det,mat in systems:
        for b in product(*(set(bounds[j]) for j in pos)):
            z=[dot(a,b)*(1 if det>0 else -1) for a in mat];f=abs(det)
            if all(f*x<=dot(z,a)<=f*y for a,(x,y) in zip(normals,bounds)):
                L=dict(zip(J,z))
                assert sum(L.values())>=f*(3*d-t[i])
                for j in J:
                    k,l=rem(i,j)
                    assert L[j]+min(L[k],f*u[k])+min(L[l],f*u[l])>=f*d
                return True
    return False
def examples():
    # boundary and the three examples in Proposition 2.3
    families=[[(Q(3,4),Q(1,12),Q(1,12),Q(1,12))]+[(0,)+tuple(Q(11,12) if j==i else Q(1,24) for j in range(1,4)) for i in range(1,4)]]
    for base,d in [((0,0,3,3),26),((1,1,1,4),29),((1,1,1,1),16)]:
        families.append([tuple(Q(base[j]+d*int(j==i),sum(base)+d) for j in I) for i in I])
    for n,(points,expected) in enumerate(zip(families,(Q(1,2),Q(9,16),Q(7,12),Q(3,5))),1):
        m=moments(points)
        assert sum(m[1])==expected and sum(interval(m,i) for i in I)==n and sum(raw(m,i) for i in I)==n
        print('PASS individual indices',n,'theta',expected)
    rng=Random(620)
    small=[tuple(Q(t,4) for t in p) for p in product(range(5),repeat=4) if sum(p)==4]
    families.extend((a,b) for a,b in combinations(small,2))
    for j in range(260):
        def draw():
            a=sorted([0,24]+[rng.randint(0,24) for _ in range(3)])
            return tuple(Q(b-a,24) for a,b in zip(a,a[1:]))
        families.append([draw() for _ in range(rng.randint(2,12))])
    hist=Counter()
    for points in families:
        data=moments(points)
        for i in I:
            yes=interval(data,i);hist[yes]+=1
            assert yes==raw(data,i),(points,i)
    print('PASS interval vs independent 3-plane vertices',hist)
def shifts():
    # Consider lower/upper endpoints for opposite pairs (01,02,03).
    ideals=[]
    for bits in range(1,128,2):
        ok=lambda i:(bits>>i)&1
        if all(not ok(i) or all(ok(j) for j in range(8) if i&j==j) for i in range(8)):
            ideals.append(bits)
    assert len(ideals)==18
    patterns=set()
    for family,a,b,h,k in product(ideals,(-1,1),(-1,1),(0,1),(0,1)):
        lo=(0,a,b);up=(0,-a*h,-b*k)
        total=[0,0,0]
        for order in permutations(idx):
            used=0;z=list(lo)
            for i in order:
                used|=1<<i
                if (family>>used)&1:z[i]=up[i]
                else:
                    z[i]=-sum(z[j] for j in idx if i!=j)
                    break
            assert sum(z)==0
            total=[x+y for x,y in zip(total,z)]
        patterns.add(tuple(Q(t,6) for t in total))
    assert len(patterns)==31
    d=(1,-1,0,0)
    def numerator(y):
        return max(abs(4*t-sum(y)) for t in y)
    def allmid(s,i,j,c):
        # y_ij limited by own row sum and by compatible opposite residual placements.
        k,=rem(i,j,c)
        def x(i,j):
            a,b=edge(i,j)
            if a!=0:a,b=rem(a,b)
            return d[i]+d[j]+s[b-1]
        lower=(0,-x(i,c)-x(i,k),x(i,j)+x(j,c))
        upper=(x(i,j),-x(i,c),x(i,j)+x(j,k)+x(j,c))
        return x(i,j),[Q(a+b,2) for a,b in product(lower,upper)]
    mx=0;n=0;star=0
    for s in patterns:
        for i,j in permutations(I,2):
            c,t=rem(i,j)
            x,a=allmid(s,i,j,c);_,b=allmid(s,i,j,t)
            for u,v in product(a,b):
                mx=max(mx,numerator([0,x,u,v]));n+=1
            star=max(star,numerator([0,d[i]+d[j],d[j],d[j]]))
    assert n==30132 and mx==6 and star==3
    print('PASS slope enumeration ideals',len(ideals),'averages',len(patterns),'choices',n,'maxima',mx,star)
def sharps():
    Z=lambda i:tuple(Q(j!=i,3) for j in I)
    A=lambda i,k:tuple(Q(1 if j in (i,k) else 4,10) for j in I)
    cases=[([(0,0,Q(1,2),Q(1,2)),Z(2),Z(3)],{(0,1)}),
           ([A(0,1),A(0,2),Z(1),Z(2),Z(3)],{(0,1),(0,2)}),
           ([A(0,1),A(2,3),*map(Z,I)],{(0,1),(2,3)})]
    for g,edges in cases:
        d=tuple(Q(t,10) for t in (2,2,3,3)) if len(g)==3 else (Q(1,4),)*4
        def rho(pts):
            lo,_,m=moments(pts)
            return {e:m[e]+sum(lo[j] for j in rem(*e)) for e in E}
        r=rho(g+[d])
        assert {e for e,z in r.items() if z<Q(1,4)}==edges
        assert min(z for e,z in r.items() if e not in edges)>=Q(1,3)
        if len(g)==3:
            assert all(x+y>=Q(1,3) for p in g+[d] for x,y in combinations((p[0]+p[1],p[2],p[3]),2))
        else:
            assert all(p[j]>=Q(1,10) for j in I for p in g+[d] if p!=Z(j))
            for i,j in edges:assert all(p[i]+p[j]>=Q(1,3) for p in g+[d] if p!=A(i,j))
        for t in range(len(g)):
            alt=rho(g[:t]+g[t+1:]+[d])
            assert any(alt[e]>=Q(1,4) for e in edges)
        print('PASS witness generators',len(g),'bad edges (zero based)',edges)
if __name__=='__main__':shifts();sharps();examples()
