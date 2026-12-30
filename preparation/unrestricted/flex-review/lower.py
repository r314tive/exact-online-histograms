"""Finite equalities used by the universal lower bound. Original, unsymmetrised rows.
Input construction and the exact exposed-face certificate are from Sections 9 and 10.
No reference branch array, other primal witness or numerical optimization is used.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement
from collections import Counter,defaultdict
import runpy

if not __debug__:
    raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
cert=runpy.run_path(str(here.parents[1]/'constrained'/'face_check.py'))
lp,cost,allow=cert['exposed'](True)
# Homogenise with the constant 1 in position -1. Disallow the constant as a pivot.
basis=cert['Basis']()
rows=[{k:x for k,x in row.items() if k in allow}|({-1:-l} if l else {})
      for row,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u]
assert len(rows)==57799 and basis.fill(rows,ignore=(-1,))==9024
del rows,cost
print('PASS original equality system, 57799 rows, augmented rank 9024')
A=range(5)
I=range(1,5)
Y=list(combinations_with_replacement(A,5))
U=[tuple(j for j in A if i!=j) for i in A]
T={ (0,0,0,j) for j in I }
def V(i,j):return (0,0)+tuple(k for k in I if k not in (i,j))
E={V(i,j) for i,j in combinations(I,2)}
def cell(c,w):
    if c<0:return (-1,'S')
    return (c,U.index(w)) if w in U else (c,w)
ind=defaultdict(dict)
for k in sorted(allow):
    name=lp.var[k]
    if len(name)!=4:continue
    i,b,c,t=name
    if c==-2 or (c==-1 and Y[t]!=tuple(A)):continue
    w=list(Y[t])
    if c>=0:w.remove(c)
    if not basis.reduce({k:1}):continue
    key=cell(c,tuple(w))
    assert key not in ind[i,b]
    ind[i,b][key]=k
assert len(ind)==123
# 951 branches have both residual and distinguished skip zero, including any
# zero branches. At most 123 can contribute in the projection used here.
M={};N={};P={};R={};D={};Qb={};Eb={};B={}
for i,k in zip(I,(45,34,27,21),strict=True):
    M[i]=(k-1,-1);N[i]=(k-1,0);P[i]=(k,0)
    R[i]=(k,1+i%4);Qb[i]=(k,i)
    D[i]=(132+2*i,-1);Eb[i]=(75,i);B[i]=(k-1,i)
H=(75,0)
sp=set(M.values())|set(N.values())|{(k,b) for k,_ in P.values() for b in A}
assert len(sp)==28 and sp<=ind.keys()
ordinary=set(ind)-sp
diag={ab for ab in ordinary if any((i,i) in ind[ab] for i in A)}
off=ordinary-diag
assert len(off)==87 and len(diag)==8
assert all(all(c<0 or j in A for c,j in ind[ab]) for ab in ordinary)
assert all(set(ind[ab])&{(0,j) for j in A}=={(0,0)} for ab in diag)
assert all((-1,'S') not in ind[ab] for ab in diag)
print('PASS 123 possible non-pure branches, 87 off, 8 diagonal, 28 exceptional')

def coord(ab,c,j):
    k=ind[ab].get((c,j))
    return {} if k is None else {k:1}
def add(*rs):
    vals=Counter()
    for r in rs:vals.update(r)
    return {k:x for k,x in vals.items() if x}
def scale(x,r):return {k:x*y for k,y in r.items() if x*y}
def test(r,x=0):
    assert not basis.reduce(add(r,{-1:-x})),(r,x)
def eq(r,s):test(add(r,scale(-1,s)))
def supp(ab,c):return {j for (a,j) in ind[ab] if a==c}
def total(ab,c,part):
    return add(*(coord(ab,c,j) for j in part))
def diags(ab):return {j for j in A if (j,j) in ind[ab]}
def row(ab,c):return total(ab,c,supp(ab,c))

m=Q(224,123);r=Q(112,69)
edges={}
for i in I:
    # Fields not listed are not used in the proof.
    j=1+i%4
    test(coord(M[i],j,i),m)
    test(coord(P[i],j,i),r)
    assert supp(M[i],i)<=E and supp(P[i],i)<=T
    for c in A:
        assert supp(M[i],c)<=({i}|{V(i,l) for l in I if l!=i and l!=c})
        assert supp(P[i],c)<=({i}|T)
    assert not diags(M[i]) and not diags(P[i])
    assert supp(N[i],i)==supp(R[i],i)=={i}
    assert all(diags(ab)=={i} and 0 not in supp(ab,0) for ab in (N[i],R[i],Qb[i]))
    assert all(not supp(ab,c)&T for ab in (R[i],Qb[i]) for c in A)
    assert not supp(Qb[i],i)&E and i not in supp(Qb[i],0)
    test(total(N[i],j,T),m)
    test(coord(R[i],i,i),r)
    test(coord(Qb[i],i,i),3*r/4)
    for c in A:
        assert supp(Qb[i],c)&E<={V(i,l) for l in I if l!=i}
    for l in I:
        if i==l:continue
        v=V(i,l)
        k=scale(1/m,coord(M[i],i,v))
        if i<l:edges[i,l]=k
        else:eq(k,edges[l,i])
        eq(k,scale(1/r,coord(R[i],l,v)))
        eq(k,scale(1/r,coord(Qb[i],l,v)))
        eq(row(R[i],l),row(R[i],i))
    eq(row(M[i],i),row(M[i],j))
test(add(*edges.values()),3)
test(add(*(coord(R[i],0,i) for i in I)),r)
print('PASS symmetric edge weights, degrees, exceptional support and diagonal masses')

# Every nonempty D of at most three indices, all simple graphs with >=3 edges
# and no isolated vertices. Further constraints on x_ij are unnecessary.
pairs=list(combinations(I,2))
minima=[]
for n in (1,2,3):
    bounds=[]
    for selected in combinations(I,n):
        for mask in range(64):
            support=[e for j,e in enumerate(pairs) if mask>>j&1]
            if len(support)<3:continue
            ns={j:{v for v in I if tuple(sorted((j,v))) in support} for j in I}
            if not all(ns.values()):continue
            extra=sum(len(neigh&set(selected))-int(neigh<=set(selected)) for neigh in ns.values())
            assert extra>=n-1
            bounds.append(extra)
    minima.append(min(bounds))
assert minima==[0,1,2]
print('PASS graph minima',minima,'for 1, 2, 3 missing diagonal witnesses. At least 19 exceptional labels.')

# Ordinary diagonal witnesses have independent projections on columns (j,j), j>0.
for i,s in zip(I,(119,129,132,141),strict=True):
    assert (s,i) in diag
    for j in I:test(coord((s,i),j,j),Q(4,9)*int(i!=j))
# Two fixed uniform projections separate the distinguished skip from the G matrix.
for ab,g,s in [((22,4),Q(56,5),Q(56,5)),((75,-1),3,12)]:
    assert ab in off
    test(coord(ab,-1,'S'),s)
    for c in A:
        for j in A:test(coord(ab,c,j),g*int(c!=j))
# The combined C_i has rank-four complement W_i with an additional U direction.
def Ci(i,c,j):
    return add(scale(Q(3,4),coord(Eb[i],c,j)),scale(Q(9,8),coord(D[i],c,j)))
def joint(i,c,j):
    return add(coord(Eb[i],c,j),scale(Q(41,112),coord(B[i],c,j)))
for i in I:
    assert {Eb[i],D[i],B[i]}<=off
    assert (-1,'S') not in ind[Eb[i]] and (-1,'S') not in ind[D[i]]
    assert all(i not in supp(ab,c) for ab in (Eb[i],D[i]) for c in A)
    test(row(Eb[i],0),2)
    test(row(D[i],0),Q(4,3))
    test(add(coord(Eb[i],i,0),scale(-Q(23,56),coord(Qb[i],i,0))),Q(1,2))
    test(joint(i,-1,'S'),Q(9,2))
    # sum_{j in I, j!=i} W_i(i,j) = C_i(i,0) >= 3/8.
    test(add(*(Ci(i,i,j) for j in A)),3)
    for c in A:
        for j in A:
            if c==j:continue
            if c!=i:test(Ci(i,c,j),int(j!=i))
            if c==0:
                test(add(joint(i,c,j),scale(-Q(2,3)/r,coord(R[j],0,j))),Q(5,6))
            else:
                test(joint(i,c,j),Q(3,2) if j==0 else Q(5,6))
print('PASS 4 diagonal labels, rank 6 and strict nonnegative gap for augmented off block')
print('BOUND at least 19 + 4 + 7 = 30 labels outside branches with F = S01234 = 0')
