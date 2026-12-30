"""Eliminate in the unquotiented cost system with the peak and free seventh masses.
Only the original cost certificate and the earlier constrained verifier are needed.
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
 q={}
 for i in I:
    opts=[combo((1,price(i,0)),(-1,price(i,j)),(-4,one)) for j in I if j!=i]
    for v in opts:eq((1,v),(-1,opts[0]))
    q[i]=opts[0]
 eq((-1,one),*((1,v) for v in q.values()))
 assert face['Basis']().fill([B.reduce(x)for x in q.values()])==4
 print('PASS 12 expressions q_i = d(0) - d(j) - 4, normalization, four independent affine forms')
 a=Q(123,112);b=Q(69,56)
 for i,j,k in permutations(I,3):
    eq((b,free(P(i),i,t(j))),(1,q[j]),(-1,one))
    eq((a,free(N(i),k,t(j))),(1,q[j]),(-1,one))
    eq((a,free(N(i),j,t(j))),(1,q[j]),(1,q[i]),(-1,one))
    eq((b,free(P(i),j,t(j))),(-1,q[i]))
    eq((1,free(P(i),k,t(j))))
    assert B.reduce(combo((a,free(N(i),k,t(j))),(1,q[i]),(-1,one)))
 print('PASS 24 triples, four exact formulas each, forbidden cells and 24 wrong-index controls')
 rows=[f(i)for i in I for f in (N,P)]
 supp={(r,c):set(v for v in X if B.reduce(free(r,c,v)))for r in rows for c in A}
 for r,s in combinations(rows,2):
    assert any(not (supp[r,c]&supp[s,c]) for c in A)
 print('PASS all 28 support separations')
if __name__=='__main__':main()
