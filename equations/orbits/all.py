"""Proof checker for the complete proper-subset statement.
Run python3 -IBS all.py in the orbits directory.
Only the witness list, arithmetic primitives in verify.py and Python stdlib are used.
"""
if not __debug__: raise SystemExit('enable assertions')
import json
from collections import Counter
import runpy
from pathlib import Path
base=Path(__file__).resolve().parent
tools=runpy.run_path(str(base/'verify.py'))
for name in 'sys platform Path sha256 comb gcd Q product g h xyz T S pmul pgcd strike build sylvester peval'.split():
    globals()[name]=tools[name]
assert __debug__
points=sorted(S)
assert len(points)==16
def maskY(V):
    return sum(1<<j for j,p in enumerate(points) if p in V)
def rotations(V):
    return [{p[k:]+p[:k]for p in V}for k in range(3)]
def rank(A):
    if not A:return 0
    M=[list(map(Q,v)) for v in A]
    k=0
    for j in range(len(M[0])):
        i=next((i for i in range(k,len(M))if M[i][j]),None)
        if i is None:continue
        M[k],M[i]=M[i],M[k]
        div=M[k][j]
        M[k]=[v/div for v in M[k]]
        for i in range(k+1,len(M)):
            t=M[i][j]
            M[i]=[x-t*y for x,y in zip(M[i],M[k])]
        k+=1
    return k
cells=sorted({(y,z)for _,y,z in S})
assert len(cells)==8
def mon(q,d):
    y,z=q
    return [y**i*z**j for i in range(d+1)for j in range(d+1-i)]
def cell_summary():
    A=[q for q in cells if sum(p[1:]==q for p in points)>=2]
    assert len(A)==rank([mon(q,2)for q in A])==6
    from itertools import combinations
    for B in combinations(cells,7):
        assert rank([mon(q,2)for q in B])==6
        assert rank([mon(q,3)for q in B])==7
    # Cache feasibility by lengths for each cyclic projection.
    return A
def admissible_axis(m):
    # Bitsets at cells ordered by (y,z). A singleton outside A can be
    # tested by the support of its quadratic interpolation functional.
    X=[(m&bits).bit_count()for bits in masks]
    if sum(bool(c)for c in X)>7:return False
    M=sum((c>=2)<<i for i,c in enumerate(X))
    B=sum((c==3)<<i for i,c in enumerate(X))
    if any(c==2 and required1[B][i] for i,c in enumerate(X)):return False
    return all(not required2[M][i] for i,c in enumerate(X) if c==1)
def eight(m):
    # Seven or fewer handled separately. Missing ninth direction is (1,1).
    X=[(m&bits).bit_count()for bits in masks]
    if min(X)!=1 or max(X)!=2:return False
    pairs=[p for p,c in zip(cells,X) if c==2]
    single=[p for p,c in zip(cells,X) if c==1]
    L=[mon(q,2)for q in pairs+[(1,1)]]
    if not all(rank(L+[mon(q,2)])==len(L)+1 for q in single):return False
    rows=[p+(1,)for i,p in enumerate(points)if m&(1<<i)and p[1:]in single]
    return rank(rows)==4
def spans(masks,d):
    rows=[mon(cell,d)for cell in cells]
    out={}
    for i in range(256):
        if i|masks!=masks:continue
        mat=[r for k,r in enumerate(rows) if i&(1<<k)]
        assert rank(mat)==len(mat)
        out[i]=[rank(mat+[r])==len(mat)for r in rows]
    return out
def shift_pow(a,b,d):
    return [comb(d,j)*a**(d-j)*b**j for j in range(d+1)]
depth_counts=Counter()
def certify_pos(f):
    assert f and f[-1]>0 and len(f)%2
    if len(f)==1:return
    deg=len(f)-1
    def map_test(a,b,c,d):
        # q(t) = (c+d*t)^degree f((a+b*t)/(c+d*t)).
        q=[0]*(deg+1)
        for i,v in enumerate(f):
            for j,u in enumerate(pmul(shift_pow(a,b,i),shift_pow(c,d,deg-i))):
                q[j]+=u*v
        assert q[0]>0
        return min(q)>=0
    r=1
    while not (map_test(r,1,1,0) and map_test(-r,-1,1,0)):
        r*=2
        assert r<=2**45
    def bisect(a,b,k=0):
        assert k<=65
        if map_test(a,b,1,1):
            depth_counts[k]+=1
            return
        mid=Q(a+b,2)
        bisect(a,mid,k+1)
        bisect(mid,b,k+1)
    bisect(-r,r)
exp=sorted((p for p in product(range(3),repeat=3) if sum(p)<=3),key=lambda p:(sum(p),p))
assert len(exp)==17
def eval_dense(x,y,z,coeff):
    assert len(coeff)==17
    return sum(r*x**i*y**j*z**k for (i,j,k),r in zip(exp,coeff))
def verify_table(m,cert):
    _,j,A,a,B,b=cert
    assert j in range(3) and A and B
    assert all(type(u)==int for u in [A,B,*a,*b])
    for u in T:
        def F(v,w):
            return A*g(v)+eval_dense(*xyz(u,v,w,j),a)
        def G(v,w):
            return B*g(w)+eval_dense(*xyz(u,v,w,j),b)
        F1=build(F,2);G1=build(G,3)
        assert G1[3]==[B]
        D=sylvester(F1,G1)
        assert D
        for v in T:D,_=strike(D,v)
        certify_pos(D)
        for v in T:
            R=pgcd([peval(row,v)for row in F1],[peval(row,v)for row in G1])
            for w in T:
                R,k=strike(R,w)
                p=xyz(u,v,w,j)
                idx=points.index(p) if p in S else 16
                assert (k>0)==bool(m&(1<<idx)),(m,p,k)
            certify_pos(R)
if __name__=='__main__':
    A=cell_summary()
    print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0])
    paths=['verify.py','all.py','witnesses.json']
    for name in paths:print(name,sha256((base/name).read_bytes()).hexdigest())
    print('points',points)
    print('double or triple cells in S',A)
    masks=[maskY([p for p in points if p[1:]==cell])for cell in cells]
    required1=spans(sum((q.bit_count()==3)<<i for i,q in enumerate(masks)),1)
    required2=spans(sum((q.bit_count()>=2)<<i for i,q in enumerate(masks)),2)
    assert not admissible_axis(65535)
    seen=set()
    C=Counter();E=Counter();H=Counter()
    witnesses={int(k):v for k,v in json.loads((base/paths[-1]).read_text()).items()}
    unchecked=[]
    for m in range(1,65535):
        if m in seen:continue
        y={points[i]for i in range(16)if m&(1<<i)}
        orbit={maskY(r) for r in rotations(y)}
        assert min(orbit)==m and not seen&orbit
        seen.update(orbit)
        if any(admissible_axis(j) for j in orbit):
            C[len(y)]+=len(orbit)
        elif any(eight(j) for j in orbit):
            H[len(y)]+=len(orbit)
        else:
            if m not in witnesses:
                unchecked.append(m)
                continue
            verify_table(m,witnesses.pop(m))
            E[len(y)]+=len(orbit)
    print('covered by interpolation',sorted(C.items()),sum(C.values()))
    print('covered by eight directions',sorted(H.items()),sum(H.values()))
    print('covered by explicit determinants',sorted(E.items()),sum(E.values()))
    print('positive bounded intervals by bisection depth',sorted(depth_counts.items()))
    print('missing',unchecked,'leftover',list(witnesses))
    assert seen==set(range(1,65535)) and not witnesses and not unchecked
    assert sum(C.values())+sum(H.values())+sum(E.values())==65534
    print('PASS all 65535 proper subsets including the empty set by the constant one.')
