"""Finite part of the proof. Python 3.9+ standard library, no external input."""
from collections import Counter, defaultdict
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from math import gcd

P = sorted([tuple(a.count(i) for i in range(5)) for a in CR(range(5), 3)],
           key=lambda p: -p.count(0))
assert len(set(P)) == 35
V = [tuple(a*b for a,b in CR(p,2)) for p in P]
S5 = [tuple(P.index(tuple(p[i] for i in g)) for p in P) for g in permutations(range(5))]

def orbit(B):
    return {tuple(sorted(g[i] for i in B)) for g in S5}

def points(B):
    return ' '.join(''.join(map(str,P[i])) for i in B)

def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))

def matrix(B):
    return [P[i] for i in B]

def qmatrix(B):
    return [V[i] for i in B]

def primitive(x):
    d=gcd(*x) or 1
    return tuple(i//d for i in x)

def reduce(A):
    U=list(A)
    piv=[]
    for j in range(len(A[0])):
        r=len(piv)
        for k in range(r,len(U)):
            if U[k][j]: break
        else: continue
        U[k],U[r]=U[r],U[k]
        row=U[r]
        for k,w in enumerate(U):
            if k!=r and w[j]:
                U[k]=primitive([row[j]*a-w[j]*b for a,b in zip(w,row)])
        piv.append(j)
    return U[:len(piv)],piv

def rank(A):
    return len(reduce(A)[1])

def kernel(A):
    U,piv=reduce(A)
    out=[]
    for j in range(len(A[0])):
        if j in piv: continue
        row=[0]*len(A[0])
        row[j]=1
        for w,i in zip(U,piv):
            a=-w[j]*row[j]
            row=[u*w[i] for u in row]
            row[i]=a
        z=primitive(row)
        assert any(z) and all(dot(z,v)==0 for v in A)
        out.append(z)
    return out

def sections(k):
    # Every k-dimensional linear span of lattice nodes with at least 2k-1 nodes.
    hit=set()
    for b in C(range(35),k):
        h=kernel(matrix(b))
        if len(h)!=5-k: continue
        L=tuple(i for i,p in enumerate(P) if all(dot(p,u)==0 for u in h))
        if len(L)>=2*k-1: hit.add(L)
    return hit

def admissible(B):
    S=set(B)
    return all(len(S&r)<k for k,r in banned)

def gradient(f,p):
    z=[0]*5
    for a,(i,j) in zip(f,CR(range(5),2)):
        z[i]+=a*p[j]
        z[j]+=a*p[i]
    return z

def nine():
    counts=Counter()
    extensions=set()
    for H in sorted({min(orbit(b)) for b in hs[4] if len(b)>=9}):
        f=kernel(matrix(H))[0]
        stab=[g for g in S5 if tuple(sorted(g[i] for i in H))==H]
        local=[(k,r) for k,r in banned if len(r&set(H))>=k]
        for B in C(H,9):
            S=set(B)
            if any(len(S&r)>=k for k,r in local): continue
            if B!=min(tuple(sorted(g[i] for i in B)) for g in stab): continue
            assert not any(admissible(B+(i,)) for i in H if i not in S)
            r=rank(qmatrix(B))
            F=kernel(qmatrix(B))
            # The restrictions have dimension 10-r on H. At the first node
            # their differentials on H have full rank, modulo the normal f.
            assert r in (8,9)
            assert rank([f]+[gradient(q,P[B[0]]) for q in F])==1+(10-r)
            counts[r]+=1
            if r==8:
                print('9-plane rank 8',points(B))
                for i in range(35):
                    if i not in H:
                        assert admissible(B+(i,)) and rank(qmatrix(B+(i,)))==9
                        extensions.add(min(orbit(B+(i,))))
    assert counts=={8:1,9:15}
    print('9-plane orbits by rank',dict(counts))
    return extensions

def supports(k):
    # Two positive sums of pp^T that agree have the same entry support.
    bits=[sum(1<<j for j,z in enumerate(v) if z) for v in V]
    halves=defaultdict(list)
    for B in C(range(35),k):
        mask=s=0
        for i in B:
            mask|=bits[i]
            s|=1<<i
        halves[mask].append((s,B))
    seen=set()
    count=0
    out=[]
    for A in halves.values():
        for (u,p),(v,q) in C(A,2):
            if u&v or (u|v) in seen: continue
            B=tuple(sorted(p+q))
            images=orbit(B)
            seen.update(sum(1<<i for i in J) for J in images)
            count+=1
            if not admissible(B) or rank(matrix(B))!=k: continue
            rr=rank(qmatrix(B))
            if rr==2*k: continue
            # A full-support circuit is necessary. A smaller circuit is dealt
            # with in the appropriate lower-dimensional branch.
            relations=kernel(list(zip(*qmatrix(B))))
            if len(relations)==1 and all(relations[0]):
                assert rr==2*k-1
                out.append(min(images))
    print('equal support, disjoint',k,count,'circuits',len(out))
    return sorted(out)

def products(B,h=()):
    # All products of two hyperplanes spanned by nodes, upper/lower
    # factors seen in H when h is supplied. Representatives orthogonal to h.
    planes={}
    for b in C(B,4-len(h)):
        L=kernel(matrix(b)+list(h))
        if len(L)!=1: continue
        U=frozenset(i for i in B if dot(P[i],L[0])==0)
        planes[U]=L[0]
    return [(u,v) for (a,u),(b,v) in C(planes.items(),2) if len(a|b)==len(B)]

def coeff(u,v):
    return tuple(u[i]*v[j]+(u[j]*v[i] if i!=j else 0) for i,j in CR(range(len(u)),2))

def restriction(Q,W):
    return coeff(*[tuple(dot(u,w) for w in W) for u in Q])

def octad(B):
    h=kernel(matrix(B))[0]
    W=kernel([h])
    net=products(B,[h])
    assert rank([restriction(Q,W) for Q in net])==3
    usable=[]
    for Q in net:
        T=kernel([h,*Q])
        assert len(T)==2
        # Coefficients in order x^2, xy, y^2, so the dual matrix has
        # diagonal entries a,c and off-diagonal entry b.
        normal=kernel([restriction(F,T) for F in net])
        assert len(normal)==1
        a,b,c=normal[0]
        if a*c<b*b: usable.append(restriction(Q,W))
    r=rank(usable)
    print('octad',points(B),'products',len(net),'usable',len(usable),'rank',r)
    if r==2:
        assert all(P[i][4]==0 for i in B)
        if B==(0,1,6,14,25,26,28,31):
            q1=((0,0,1,0,0),(1,1,-2,1,0))
            q2=((0,0,0,1,0),(1,1,1,-2,0))
        else:
            assert B==(5,6,9,11,13,17,28,31)
            q1=((0,0,1,0,0),(1,1,-2,1,0))
            q2=((0,0,0,1,0),(2,2,-1,-1,0))
        assert rank(usable+[restriction(q,W) for q in (q1,q2)])==2
        assert rank([restriction(q,W) for q in (q1,q2)])==2
        e=(1,-1,0,0,0)
        assert any(dot(a,e)*dot(b,e) for a,b in net)
    else:
        assert r==3
    # Verify a stronger fact, independent of the premise. Three products
    # already cut the eight nodes on the whole real projective H.
    for T in C(net,3):
        if all(len(Z:=kernel([h,*L]))==1 and
               any(rank([Z[0],P[i]])==1 for i in B) for L in product(*T)):
            break
    else: raise AssertionError('No product basis for the octad')
    assert rank([restriction(Q,W) for Q in T])==3
    return r

def contains_only(B,w):
    s=sum(w)
    if s==0: return True
    if s<0: return contains_only(B,tuple(-a for a in w))
    return 3*min(w)<-s or any(all(3*u==s*v for u,v in zip(w,P[i])) for i in B)

def split(B):
    for T in C(products(B),4):
        if len({a for Q in T for a in Q})!=8: continue
        if all(len(R:=kernel(L))==1 and contains_only(B,R[0]) for L in product(*T)):
            assert all(all(dot(P[i],u)*dot(P[i],v)==0 for i in B) for u,v in T)
            return T

def pentagon(B):
    # Reorder so that y_i y_{i+1} are the five forbidden products.
    order=(0,3,2,1,4)
    assert all(all(P[j][order[i]]*P[j][order[(i+1)%5]]==0 for i in range(5))
               and sum(x*x for x in P[j])==5 for j in B)
    # Verify pairwise independence and the cubic identity. Evaluating at
    # four distinct projective parameters suffices for a binary cubic.
    R=((1,0),(-2,3),(0,1),(1,-3),(-1,2))
    assert all(rank([a,b])==2 for a,b in C(R,2))
    for u in range(4):
        r=[3*dot(a,(1,u)) for a in R]
        r[3]//=3
        assert sum(r[i]*r[(i+2)%5]*r[(i+4)%5] for i in range(5))==0

if __name__=='__main__':
    hs={k:sections(k) for k in (2,3,4)}
    banned=[(2*k-1,set(L)) for k in (2,3) for L in hs[k]]
    print('sections', [len(hs[k]) for k in (2,3,4)], flush=True)
    H9=nine()
    E=supports(4)
    assert len(E)==12
    assert Counter(octad(B) for B in E)=={3:10,2:2}
    H8=set()
    for B in E:
        h=kernel(matrix(B))[0]
        for U in C([i for i,p in enumerate(P) if dot(p,h)],2):
            if admissible(B+U):
                assert rank(qmatrix(B+U))==9
                H8.add(min(orbit(B+U)))
    H6=supports(5)
    assert len(H6)==18
    failures=[]
    for B in H6:
        assert max(len(set(B)&set(H)) for H in hs[4])<=6
        T=split(B)
        if T:
            print('products',points(B),T)
        else:
            failures.append(B)
            pentagon(B)
            print('pentagon',points(B))
    assert len(failures)==1
    for k,S,expected in [(6,H6,(18,1137)),(8,H8,(698,64335)),(9,H9,(11,900))]:
        outcome=len(S),sum(len(orbit(B)) for B in S)
        print('rank 9, bin',k,'orbits and labelled sets',outcome)
        assert outcome==expected
    print('PASS')
