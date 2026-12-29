"""Finite combinatorial and rational checks, standard library only."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations as pairs, combinations_with_replacement as multisets
from math import comb, prod
if not __debug__: raise SystemExit('Enable assertions')
alphabet = tuple(range(5))
i = 0
J = alphabet[1:]
u = (1,)*5
def add(x,t,a=1):
    return tuple(n+a*(k==t) for k,n in enumerate(x))
def hole(i,j):
    return add(add(u,i,-1),j)
def missing(x):
    return frozenset(k for k in alphabet if not x[k])
def doubled(x):
    return frozenset(k for k in alphabet if x[k]>=2)
def vectors(n):
    for w in multisets(alphabet,n):
        yield tuple(w.count(j) for j in alphabet)
answers = list(vectors(5))
def fits(x,z):
    return all(a<=b for a,b in zip(x,z))
def num(z,y):
    return prod(comb(n,k) for n,k in zip(z,y))
def ideal(z,y,t):
    return num(add(z,t),y)-min(num(add(z,g),y) for g in alphabet)
def test(z,t):
    return ideal(add(z,i),u,t) - sum(F(prod(c or 1 for c in y)*num(add(z,i),y),3) for y in answers if missing(y)=={i,t})
assert Counter(len(missing(z)) for z in answers)=={0:1,1:20,2:60,3:40,4:5}
for j in J:
    h=hole(i,j)
    C=add(h,j)
    G=add(h,i)
    assert min(num(add(h,g),h) for g in alphabet)==1
    assert num(add(C,i),h)==3 and num(add(C,i),u)==3
    assert num(add(G,i),h)==1 and num(add(G,i),u)==4
    assert ideal(add(C,i),u,i)==2 and ideal(add(G,i),u,i)==0
    assert ideal(G,u,i)==1 and ideal(C,h,i)==0
    assert num(add(add(C,i),i),h)==3
    available=[y for y in answers if all(fits(y,add(add(h,g),i)) for g in alphabet)]
    assert set(available)=={h,u}|{hole(t,j) for t in J if t!=j}
    for t in J:
        assert test(C,t)==int(t!=j)
        if t!=j:
            assert [y for y in available if not y[t]]==[hole(t,j)]
            assert ideal(G,hole(t,j),i)==1
    for g in J:
        if j==g:continue
        P=add(h,g)
        assert P==add(hole(i,g),j)
        assert num(add(P,i),h)==num(add(P,i),hole(i,g))==2
        assert num(add(P,i),u)==4 and num(add(P,i),hole(g,j))==1
        assert ideal(P,h,i)==0 and ideal(add(P,i),u,i)==2
        assert ideal(add(P,i),u,g)==0
        assert num(add(add(P,g),i),hole(g,j))==1
        for t in J:
            assert test(P,t)==F(2,3)*(t not in (j,g))
            assert F(2,3)*(test(C,t)+test(add(hole(i,g),g),t))-test(P,t)==F(2,3)
for t in J:
    cols=[y for y in answers if missing(y)=={i,t}]
    assert len(cols)==6
    for z in vectors(6):
        if missing(z)=={i,t}:
            assert test(z,t)==0
    for y in cols:
        for d in doubled(y):
            z=add(y,d)
            assert test(z,t)==0
            assert min(num(add(z,g),y) for g in alphabet)>0
            allowed=[x for x in cols if fits(x,z)]
            assert len(allowed)==len(doubled(y)) and y in allowed
            assert all(x==y or doubled(x)=={d} and x[d]==3 for x in allowed)
            assert all(not fits(y,add(x,g)) for x in allowed if x!=y for g in doubled(x))
print('exact joint numerators, first-skip supports, all H_t rows and pair restrictions verified')
# Includes repeated assignments, repeated edges, shared states and unused extras.
edge_types=list(pairs(J,2))
extra_types=[(t,j) for t in J for j in (None,)+J if t!=j]
results=Counter()
for y in range(4):
    for e in range(4-y):
        for v in range(4-y-e):
            for s0 in range(8-2*(e+v+y)):
                for edges in multisets(edge_types,e):
                    for assigned in multisets(J,v):
                        outside=set(J)-set(assigned)
                        for extras in multisets(extra_types,s0):
                            a=Counter(j for pair in edges for j in pair)
                            a.update(j for t,j in extras if j is not None)
                            irregular={t for t,j in extras if j is None}
                            good={j for j in outside if a[j]==0}
                            selected=good-irregular
                            if y==0:
                                assert any(a[j]<=1 for j in outside)
                                tag='y0'
                            elif y==1:
                                assert any(tuple(sorted(edge)) not in edges for edge in pairs(outside,2))
                                tag='y1'
                            elif y==2:
                                assert selected
                                tag='y2'
                                for t in selected:
                                    if any(j!=t and a[j]<=1 and (t,j) not in extras for j in outside):
                                        continue
                                    assert e==v==0 and set(extras)=={(t,j) for j in J if j!=t}
                                    tag='y2_obstruction'
                            else:
                                assert len(selected)>=3
                                tag='y3'
                            results[tag]+=1
print('cover cases',dict(sorted(results.items())), 'total',sum(results.values()))
assert F(3,8)+3*F(3,16)==F(15,16)
assert sum(results.values())==537812 and 105+5*(4+4)==145
H=F(31,57)
assert H<F(5,9) and 3*H/(1-3*H/20)<2 and 3*H/2<1 and F(3,4)-3*H/16>0
for q in [F(0),F(1)]:
    for r in [F(0),F(1)]:
        v=8*(1-r)
        w=F(8,3)*(F(7,2)-q*(F(5,2)+r))
        assert q*v-3*w==-28*(1-q)
        assert v-3*w<=-20*(1-q)
def poly(f,A,B,C,D=None):
    for x in map(F,[0,1,2,-1]):
        assert f(x)==A*x*x+B*x+C,(x,f(x),A*x*x+B*x+C)
    if D is not None:assert B*B-4*A*C==D<0
a=F(7,19);b=a/8;H=F(31,57)
assert 2-3*H==a and H/56==F(31,3192)>F(1,103)
assert a*a/(2*(1-a))>F(1,10) and 11*a/80>F(1,20)
for Y in map(F,[0,1,2]):
    assert 20*Y*(1-a)-(2-Y)==(259*Y-38)/19
    assert 20*Y*(1-Y-a/2)-Y*(2-Y)==Y*(272-361*Y)/19
    assert 20*Y*a/2+(2-Y)==(51*Y+38)/19
poly(lambda Y:(140*(51*Y+38)-(272-361*Y)*(259*Y-38))/19,4921,-4054,824)
Y=F(23,50)
assert F(140*7+38*12,259*12)==F(359,777)>Y
assert 4921*Y**2-4054*Y+824>0 and 9842*Y-4054>0
assert b+a/3>F(1,6) and 2*b/3==F(7,228)
f=lambda x:((1+a)*x-a)/6-((1-b)*x-a)*(1-x-F(7,228)*(2-x))
poly(lambda x:f(x)*9856/f(0),32045,-35502,9856,-2950076)
assert f(0)>0
assert b>F(7,228) and b+a/3>F(1,6)
assert 208*a>56
poly(lambda x:38*(208*x-56)-(145*x-56)*(214-221*x),32045,-35502,9856,-2950076)
print("PASS projected row identities, incidence cases and endpoint arithmetic for 31/3192")
