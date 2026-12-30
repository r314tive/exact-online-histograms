"""Independent finite checks from the shared exposed-face equations. No witness files needed."""
from pathlib import Path
import runpy, os, sys, platform
assert __debug__
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
here=Path(__file__).resolve().parent
r=runpy.run_path(str(here.parent/'common'/'rows.py'))
globals().update({k:v for k,v in r.items() if not k.startswith('__')})
al,be,ga=Q(123,112),Q(69,56),Q(45,112)
def N(i):return K[i],0
def Z(i):return K[i]+2,0
def P0(i):return K[i]+1,0
def supp(z,c):return {v for a,v in sp[z] if a==c}
def star(i):return {V(i,j) for j in notin(i)}
for i in I:
    assert supp(M(i),i)==star(i)
    assert supp(N(i),i)=={U[i]} and supp(P0(i),i)<={word(0,0,0,t)for t in I}
    assert Z(i) in pure and h(i) in pure
    assert supp(h(i),-1)=={skip(i)}
    assert supp(h(i),-2)==supp(Z(i),-2)==star(i)|{U[i]}
    common=set.intersection(sp[N(i)],*(sp[R(i,j)]for j in notin(i)))
    assert {(c,v)for c,v in common if c<0}=={(-1,skip(i)),(-2,U[i])}|{(-2,v)for v in star(i)}
    eq((al,S(N(i),skip(i))),(ga,S(Z(i),skip(i))),(-9,unit))
    eq((be,S(Qb(i),skip(i))),(be,P(Qb(i),U[i])),*((be,P(Qb(i),v))for v in star(i)),(-3,unit))
    eq((be,F(Qb(i),i,U[i])),(-Q(3,2),unit))
    for j in notin(i):
        assert supp(R(i,j),i)=={U[i]}
        eq((be,F(R(i,j),i,U[i])),(-2,unit))
        assert not any(word(0,0,0,t) in supp(R(i,j),c)for t in I for c in A)
        assert supp(Qb(i),j)&supp(M(j),j)=={V(i,j)}
        assert {k for k in I if V(i,j) in supp(Qb(k),j)}=={i}
        for z in [M(k) for k in I]+[R(k,t)for k in I for t in notin(k)]+[N(k)for k in I]:
            if z in (M(j),):continue
            if V(i,j) in supp(z,j):assert supp(z,i)<={U[i]}
        eq((be,P(R(i,j),V(i,j))),(-be,P(Qb(i),V(i,j))))
        eq((be,P(Qb(i),U[i])),(-2,unit),(-be,P(R(i,j),U[i])),(-be,S(R(i,j),sub(j,i))),
           *((-be*Q(5,46),P((W[i],j),word(0,j,j,x)))for x in notin(i,j)),
           *((be*Q(15,46),P((K[i]+2,j),word(0,j,j,x)))for x in notin(i,j)))
        for k in notin(i):
            assert supp(R(i,j),k)<=star(i)
            eq(*((be,F(R(i,j),k,v))for v in star(i)),(-2,unit))
            eq((be,F(R(i,j),k,V(i,k))),(-al,F(M(i),i,V(i,k))))
            for v in star(i):
                eq((be,F(R(i,j),k,v)),(-al,F(N(i),k,v)))
    for u,v in combinations([M(i),*(M(j) for j in notin(i)),*(R(i,j) for j in notin(i)),*(R(j,i)for j in notin(i))],2):
        if u[0]!=v[0]:assert any(not(supp(u,c)&supp(v,c))for c in A)
print('PASS supports, separations, residual masses, orientation, slack and N skip cap')
for i,j,k,l in permutations(I,4):
    branch=R(i,j)
    eq((be,F(branch,k,V(i,j))),(be,F(R(j,i),k,V(i,j))),(-al,F(M(i),i,V(i,j))))
    grouped={word(*v,k) for v in (U[i],V(i,j),V(i,l))}
    assert len(grouped)==3
    assert skip(i) not in grouped and word(*V(i,k),k)==skip(i)
    assert grouped.isdisjoint(supp(N(i),-1))
    assert {v for v in supp(branch,k) if word(*v,k) in grouped}=={V(i,j),V(i,l)}
    assert all(len(set(word(*V(i,j),c)))<5 for c in A)
    assert all(len(set(word(*V(i,l),c)))<5 for c in A)
    for z in [h(k),N(k),P0(k),Z(k),*(R(k,t)for t in notin(k))]:
        assert not {V(i,j),V(i,l)}<=supp(z,-2)
    assert all(len(star(i)&supp(N(j),i))<=1 for i,j in permutations(I,2))
print('PASS 24 grouped observable events, no skip, two residual choices, distinct U, and extra-label exclusions')
for empty in range(5):
    for missing in combinations(I,empty):
        n=8-empty
        for j in I:
            forced=len(set(missing)-{j})
            n+=forced+int(forced<3)
        assert n==[12,14,16,17,16][empty]
print('PASS 16 coverage patterns, unique M/D/Q when exactly 12')
# At equality for d_i Lp=5/3 all three comparisons Δz_j need z_j(e_i)>=1/3 + z_j(e_j).
assert (Q(5,3)/(5+4*Q(5,3)))==Q(1,7)
assert (Q(26)-Q(35,3))/8==Q(43,24)>Q(5,3)
print('PASS arithmetic 1/7 and 43/24')
