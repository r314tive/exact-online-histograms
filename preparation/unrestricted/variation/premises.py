"""Recover all the inputs to the support argument directly from the
unquotiented face of minimum mean cost. No machine at time seven is assumed.
The matrix and exact elimination code come from the preparation archive.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations,combinations,combinations_with_replacement
from collections import Counter
import runpy
if not __debug__:raise SystemExit('enable assertions')
where=Path(__file__).resolve().parents[2]
face=runpy.run_path(str(where/'constrained'/'face_check.py'))
def main():
 lp,cost,allow=face['exposed'](True)
 eqs=[{k:x for k,x in row.items() if k in allow}|({-1:-l} if l else {})
         for row,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u]
 B=face['Basis']()
 assert len(eqs)==57799 and B.fill(eqs,ignore=(-1,))==9024
 idx={j:i for i,j in enumerate(lp.var) if i in allow}
 A=tuple(range(5));I=A[1:];K=dict(zip(I,(44,33,26,20)))
 Y=list(combinations_with_replacement(A,5)); X=list(combinations_with_replacement(A,4))
 U=[tuple(k for k in A if k!=i) for i in A]
 t=lambda i:(0,0,0,i)
 P=lambda i:(K[i]+1,0)
 N=lambda i:(K[i],0)
 T=set(map(t,I))
 one={-1:Q(1)}
 def combo(*terms):
    v=Counter()
    for a,r in terms:
        for j,y in r.items():
            if j in allow or j==-1:v[j]+=a*y
    return {j:y for j,y in v.items() if y}
 def eq(*terms):
    missing=B.reduce(combo(*terms))
    assert not missing,missing
 def active(i):
    return {} if i not in idx else {idx[i]:Q(1)}
 def free(ab,c,v):
    return active((*ab,c,Y.index(tuple(sorted((*v,c))))))
 def price(i,b):
    w=(0,0,0,*[k for k in I if k!=i])
    a=[combo((best,one),(-1,prep))for (h,j),(best,prep,n) in cost.items() if j==b and tuple(sorted(h))==w]
    first,*more=a
    for v in more:eq((1,v),(-1,first))
    return first
 p={};q={}
 for i in I:
    a0=price(i,0)
    vals=[price(i,k) for k in I if k!=i]
    e0=vals[0]
    for v in vals[1:]:eq((1,v),(-1,e0))
    p[i]=combo((Q(1,4),e0),(-1,one))
    q[i]=combo((1,a0),(-1,e0),(-4,one))
 for z in [p,q]:eq((-1,one),*((1,v) for v in z.values()))
 assert face['Basis']().fill([B.reduce(r)for r in (*p.values(),*q.values())])==7
 print('PASS 57799 equations, rank 9024, 7 independent affine forms including the unit')
 a=Q(123,112);b=Q(69,56)
 M=lambda i:(K[i],-1)
 R=lambda i:(K[i]+1,1+i%4)
 G=lambda i:(K[i]+1,i)
 def others(*args):return tuple(j for j in I if j not in args)
 def V(i,j):return (0,0,*others(i,j))
 pairs=tuple(combinations(I,2))
 allowed=tuple(V(*e)for e in pairs)
 def y(i,j,c):return combo((b/2,free(R(i),c,V(i,j))))
 def edge(i,j):return combo((a/2,free(M(i),i,V(i,j))))
 allrows=[H(i) for H in (M,N,P,G,R)for i in I]
 Z={(r,c,v):B.reduce(free(r,c,v)) for r in allrows for c in A for v in X}
 def support(r,c):return {v for v in X if Z[r,c,v]}
 def total(r,c):return combo(*((1,free(r,c,v))for v in X))
 for i in I:
    assert support(R(i),i)=={U[i]}
    assert support(M(i),i)=={V(i,j) for j in others(i)}
    assert not support(G(i),i).intersection(allowed)
    eq((b,free(G(i),i,U[i])),(-Q(3,2),one))
    eq(*((1,edge(i,j))for j in others(i)),(-1,one),(-2,p[i]))
    for c in A:
        for H in (M,R,G):assert not T&support(H(i),c)
        eq((b,total(R(i),c)),(-2,one))
        eq((a,total(M(i),c)),(-2,one),(-4,p[i]))
        if c:
            eq(*((1,y(i,j,c))for j in others(i)),(-int(i!=c),one))
 for i,j in permutations(I,2):
    v=V(i,j)
    eq((1,edge(i,j)),(-1,edge(j,i)))
    eq((1,y(i,j,j)),(-1,edge(i,j)))
    eq((a,free(M(j),i,U[j])),(-2,one))
    assert support(M(j),i)<={U[j]}|{V(j,k) for k in others(i,j)}
    assert U[j] not in support(G(i),j)
    assert {k for k in I if v in support(G(k),j)}=={i}
    assert {k for k in I if v in support(M(k),j)}=={j}
    for k in others(i,j):
        assert V(j,k) not in support(G(i),j)
        eq((a,free(N(i),k,t(j))),(1,q[j]),(-1,one))
        assert B.reduce(combo((a,free(N(i),k,t(j))),(1,q[i]),(-1,one)))
    eq((b,free(P(i),i,t(j))),(1,q[j]),(-1,one))
    for c in I:
        eq((1,y(i,j,c)),(1,y(j,i,c)),(-1,edge(i,j)))
        eq((2,y(i,j,c)),(-b,free(G(i),c,v)))
        eq((2,y(i,j,c)),(-a,free(N(i),c,v)))
        eq((2,y(j,i,c)),(-a,free(M(i),c,v)))
 for L in ((M,R),(N,P)):
    for r,s in combinations([H(i)for H in L for i in I],2):
        assert any(not (support(r,c)&support(s,c)) for c in A)
 print('PASS rooted orientations, masses, caps and 12 directed choices')
 print('PASS q recovery, 24 wrong-index controls and 28 + 28 support separations')

 def skip(ab,y):return active((*ab,-1,Y.index(y)))
 def prepared(ab,v):return active((*ab,-2,v))
 def skips(ab):return {w for w in Y if B.reduce(skip(ab,w))}
 def preps(ab):return {v for v in X if B.reduce(prepared(ab,v))}
 for i in I:
    word=(0,*U[i])
    g=K[i]+1,-1
    assert skips(M(i))=={word}
    assert skips(R(i))&skips(G(i))=={word}
    assert preps(R(i))&preps(G(i))=={U[i]}|{V(i,j)for j in others(i)}
    for c in A:eq((1,total(g,c)))
    eq((b,skip(g,word)),(b,skip(G(i),word)),(-9,one))
    eq((b,skip(G(i),word)),(b,prepared(G(i),U[i])),(-3,one),
       *((b,prepared(G(i),V(i,j)))for j in others(i)))
    for j in others(i):
        assert support(M(j),i)&support(G(i),i)<={U[j]}
        assert support(M(j),j)&support(G(i),j)=={V(i,j)}
        assert not support(R(j),j)&support(G(i),j)
 print('PASS 16/27 premises in the original coordinates, four common S+P masses 3')
if __name__=='__main__':main()
