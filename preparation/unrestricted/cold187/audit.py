"""Small independent check of the rank cover and affine costs, no LP or imports from the project."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as bags, permutations
from pathlib import Path
import json
import os
import platform
import sys

if not __debug__:
    raise SystemExit("assertions required")
print("native", platform.system(), platform.release(), platform.machine(), "Python", sys.version.split()[0], "nice", (os.nice(0) if hasattr(os,'nice') else 'n/a'))
root = Path(__file__).resolve().parents[1]
I = frozenset(range(4))
arcs = tuple(permutations(sorted(I), 2))
arcset = frozenset(arcs)
E = frozenset(map(frozenset, choose(sorted(I), 2)))
triangles = [frozenset(v) for v in choose(sorted(I), 3)]
def edge(i,j):
    return frozenset((i,j))
def name(e):
    return ''.join(map(str,sorted(e)))
def names(ee):
    return ','.join(sorted(map(name,ee))) or '-'
# All exterior suppliers supported on stars, after admission to the split.
narrow = []
for k in range(7):
    for rem in choose(E, k):
        rem = set(rem)
        used = set().union(*rem)
        # Those centres which must have rank at least two in an off-axis triangle.
        for r in range(k - len(used) + 1):
            for high in choose(used, r):
                if any(sum(e <= tri for e in rem) == 3 and len(tri & set(high)) < 2 for tri in triangles):
                    continue
                narrow.append(names(rem))
                assert k == len(used) + r
                assert not k or k == 4 and all(sum(v in e for e in rem) == 2 for v in I)
assert len(narrow) == 4
print("all narrow, off-axis edge sets", sorted(narrow))

# A choice of basis symbols with repetitions covers all integer dimensions.
# u_e occurs exactly once if the axis contains u, and m_e counts its remaining rank.
# The symbols do not assume discrete coordinates of vectors in any of these spaces.
atoms = [('c',v) for v in sorted(I)] + [(kind,e) for kind in ('u','m') for e in sorted(E,key=name)]
changed = {edge(0,1),edge(0,2)}
seen = Counter()
failed = Counter()
def filter_case(z, basis):
    L = Counter(v for kind,v in basis if kind=='c')
    C = frozenset(L)
    Y = {e for kind,e in basis if kind=='u'}
    V = {e for kind,e in basis if kind=='m'}
    if sum(kind=='u' for kind,e in basis) > len(Y):
        return "duplicate unit symbol"
    seen[z] += 1
    D = len(basis)
    A = V|Y
    B = E-A
    if any(D-L[i] < 2 for i in I):
        return "source row needs rank two"
    if z>=3:
        if C & {1,2} or any(e&C for e in V):
            return "source row spans its kernel"
    elif any(not (e&C) and e not in Y for e in E):
        return "unit between absent centres"
    forced = changed - V
    if forced and not L[0]:
        return "missing source of change"
    # Directed pairs in forbidden cannot use the target component in G or L.
    forbidden = {(s,t) for s,t in arcs if t not in C}
    if L[0] == 1:
        if z<=2 and any(e in B and e&C=={0} for e in forced):
            return "unit toward absent endpoint"
        forbidden.update((s,0) for s in (1,2) if edge(0,s) in forced)
    blocked = {(s,t) for s,t in forbidden if edge(s,t) not in Y}
    may_survive = arcset - {(s,t) for s,t in forbidden if all(t not in e for e in A)}
    for s in I:
        if sum(i==s for i,j in may_survive)<2:
            return "at most one nonzero vector"
        pos = [t for i,t in arcset-blocked if s==i]
        if not pos:
            return "no positive pivot"
        if len(pos)==1:
            t = pos[0]
            opposite = I-{s,t}
            if opposite not in Y and not opposite&C:
                return "minus unit missing on opposite edge"
            if z<=2 and L[t]==1 and edge(s,t) not in Y:
                if any(edge(t,d) in B for d in opposite-C):
                    return "zero contradicts unit at missing endpoint"
    if z==1:
        sources = {s for s,t in blocked}
        targets = {t for s,t in blocked}
        if len(sources)>2 or sources&targets:
            return "single broad supplier cannot serve required branches"
        for tri in triangles:
            if all(e in B for e in E if e<=tri):
                if tri-C and any(L[v]==1 for v in tri):
                    return "line in triangle with absent centre"
        if max(L.values(),default=0)<=1 and forced&B:
            nbrs = {v for v in I-{0} if edge(0,v) in B}
            if not nbrs<=C or len(nbrs)>2 or any(e<=nbrs for e in B):
                return "line changes off axes"
    assert D+z==6 and 0 in C and len(A)==D-sum(L.values())
    return (tuple(L[v] for v in range(4)),A,Y)
# Skeletons in an arbitrary frame. 0 is the moving row except that it can
# be any of the four rows in the very last case.
skeletons = [
    (3,(1,0,0,0),'01 23'),
    (3,(1,1,0,0),'23'),
    (2,(2,1,1,0),''),
    (2,(1,1,1,0),'13'),
    (2,(1,1,1,1),''),
    (1,(2,2,0,0),'23'),
    (1,(2,1,0,0),'23 01'),
    (1,(1,1,0,0),'23 02 03'),
    (1,(1,1,0,0),'23 01 02'),
    (1,(1,1,1,0),'03 12'),
    (1,(2,1,1,1),'')]
orbit = {}
for k,(z,vec,axes) in enumerate(skeletons,1):
    for p in permutations(range(4)):
        if k!=11 and p[0]!=0:
            continue
        key = z,tuple(vec[p.index(i)] for i in range(4)),frozenset(edge(p[int(t[0])],p[int(t[1])]) for t in axes.split())
        assert orbit.setdefault(key,k)==k
kept = []
for z in range(1,5):
    for dim in range(2,7-z):
        for basis in bags(atoms,dim):
            ans = filter_case(z,basis)
            if isinstance(ans,str):
                failed[ans] += 1
                continue
            L,A,Y = ans
            k = orbit[z,L,frozenset(A)]
            if k == 4:
                assert set(i for i in I if L[i])=={0,1,2}
            if k in (8,9):
                assert A>=changed
            kept.append((k,z,L,names(A),names(Y)))
# For skeleton 3 the absent vertex need not be outside the moving pair.
print("nonduplicate dimension assignments",sorted(seen.items()))
print("rejected",dict(sorted(failed.items())))
print("case, z, ranks in order 0123, axes, axes containing u")
for row in sorted(kept):
    print(*row)
by_z = Counter(row[1] for row in kept)
by_shape = Counter(row[0] for row in kept)
assert len(kept)==len(set(kept)) and by_z=={1:20,2:6,3:4} and set(by_shape)==set(range(1,12))
print("PASS",len(kept),"assignments",sorted(by_z.items()),"case multiplicities",sorted(by_shape.items()))

# Local check of observable cost, not a reconstruction of stopping laws.
# For the pure branches h, every raw read coordinate on v+c equals P_v.
Y5 = list(bags(range(5),5))
def load(path):
    data = (root/path).read_bytes()
    print(sha256(data).hexdigest(),path)
    return json.loads(data)
def affine(base):
    doc = load(base+'.json')
    ax = load(base+'-axes.json')
    n = len(doc['layers'][2])
    law = defaultdict(lambda:[Q(0)]*8)
    read = defaultdict(lambda:[Q(0)]*8)
    for t,i,c,y,*coeff in ax:
        assert t==1 and len(coeff)==8
        values = list(map(Q,coeff))
        assert not sum(values[:4]) and not sum(values[4:])
        for actual in range(5) if c==-1 else [c]:
            for h,x in enumerate(values):
                law[i,actual,y][h]+=x
                if c>=0:
                    read[i,actual,y][h]+=x
    pset = {i for (i,c,y),r in law.items() if any(r[:4])}
    qset = {i for (i,c,y),r in law.items() if any(r[4:])}
    print('costs',n,'p only slice',len(pset),'q only slice',len(qset),'both',len(pset|qset),'intersect',len(pset&qset))
    print('p varies',sorted(pset),'q varies',sorted(qset))
    middle = doc['layers'][1]
    changed_H = []
    for i,K in enumerate([44,33,26,20]):
        weights = middle[K+1]['next_skip']
        for j in I-{i}:
            old = (0,0,*sorted(v+1 for v in I-{i,j}))
            row = []
            for c in range(5):
                target = Y5.index(tuple(sorted((*old,c))))
                row.append(tuple(sum(Q(a)*read[int(ell),c,target][h] for ell,a in weights.items()) for h in range(8)))
            assert len(set(row))==1
            if any(row[0]):
                changed_H.append((i+1,j+1))
                print('changing H',i+1,j+1,'scaled slopes',list(map(str,[56*v for v in row[0]])))
    if n==187:
        assert len(pset|qset)==21 and len(changed_H)>=2
    else:
        assert (n,len(pset),len(qset),len(pset|qset))==(190,12,8,20) and not changed_H
for base in ('refute180/step186/static187','search186/uniform190'):
    affine(base)
print('PASS affine coefficient counts and H derivatives')
