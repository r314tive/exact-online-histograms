"""Finite premises for the independent review and lower bound 190.
Uses the integer physical elimination of blind184, no price or reviewstatic code.
Run with: python3 -IBS verify.py
"""
from pathlib import Path
from hashlib import sha256
import os,runpy,sys
if not __debug__:raise SystemExit('enable assertions')
mybase=Path(__file__).resolve().parents[1]
for name in ['terminal-exact/terminal.tex','variation/responses.tex','common/common.tex','blind184/verify.py','blind189/verify.py']:
 print(sha256((mybase/name).read_bytes()).hexdigest(),name)
env=runpy.run_path(str(mybase/'blind184/verify.py'))
globals().update(env)
print('--- independent additions begin ---')
def hv(i):return K[i]+1,J0
def other(*args):return sorted(set(I)-set(args))
def comp(i,j):return set(A)-{i,j}
def P3(i,j):return ps(hv(i),edge(i,j))
for i,j in pairs:
 assert fixed(sk(L(j,i),y(i,'0'))) is None
 assert sp(L(i,j))==sp(L(j,i))
 for x in other(i,j):
    assert fixed(sk(L(i,j),y(i,x)))==fixed(sk(L(j,i),y(i,x)))==2
    assert not sk(L(i,x),y(i,x)) and not sk(L(x,i),y(i,x))
    for z in big:
        if sk(z,y(i,x)):assert sp(z)&sp(L(j,i))<={(S,y(i,x)),(P,U[x]),(P,a(i,j)),(P,n(i,x))}
 for c in A:
    for v in U.values():
        check((1,F(L(i,j),c,v)),(1,F(Dt(i),c,v)),(Q(2,3),F(E(j),c,v)),(-Q(5,42),F(J1,c,v)),(-Q(2,9),F(J2,c,v)))
 check((1,sk(L(i,j),A)),(1,sk(Dt(i),A)),(Q(2,3),sk(E(j),A)),(-Q(5,42),sk(J1,A)),(-Q(2,9),sk(J2,A)))
print('PASS reverse L supports, all 24 two-way skip demands, disjoint letters, 12 oriented identities')
def cq(i,j):return ps(excQ(i),edge(i,j))
for i in I:
 assert hv(i) in big and sp(hv(i))=={(S,q[i]),(P,U[i])}|{(P,edge(i,j))for j in other(i)}
 check((1,var[K[i]+1]),(-Q(280,23),unit),(1,sk(excQ(i),q[i])),(1,ps(excQ(i),U[i])),*((-1,P3(i,j))for j in other(i)))
 check(*((1,f(j,i))for j in other(i)for f in (P3,cq)),(-Q(41,46),var[K[i]]),(Q(41,46)*(Q(336,41)+Q(224,123)),unit),(Q(224,69),pp[i]))
 for j in other(i):
    z=(K[j]+2,i)
    assert z in big and sp(z)=={(S,y(i,j)),(P,U[j])}|{(P,a(i,x))for x in other(i,j)}
    check((46,ps(excQ(j),U[j])),(-46,sk(excR(j,i),y(i,j))),(-46,ps(excR(j,i),U[j])),(-Q(224,3),unit),
          *((-5,ps((Rt[j],i),a(i,x)))for x in other(i,j)),*((15,ps(z,a(i,x)))for x in other(i,j)))
    for x in other(i,j):check((1,delta(z,a(i,x))),(-1,delta(z,n(i,j))),(-3,ps(z,a(i,x))))
    for h in other(i,j):
        check((Q(123,112),F(excN(i),h,'000'+j)),(1,qq[j]),(-1,unit))
    check((Q(69,56),F(excP(i),i,'000'+j)),(1,qq[j]),(-1,unit))
check(*((1,var[K[i]+1])for i in I),*((-Q(41,46),var[K[i]])for i in I))
assert Q(41,46)*(Q(896,41)-Q(336,41)-Q(224,123))==Q(168,23)+Q(224,69)
assert Q(46,15)*Q(112,69)==Q(224,45)
print('PASS branch rows and columns, total, 12 nonzero preparations, 24 star discrepancies')
def witnessmenus(i,j):
 return [[(excN(i),min(other(i,t)),'000'+t) for t in other(i)],
         [(excP(i),i,'000'+t)for t in other(i)],
         [(excM(i),i,edge(i,j))],
         [(excR(i,h),j,edge(i,j))for h in other(i)],
         [(excQ(i),j,edge(i,j))]]
for u,v in choose(I,2):
 x,l=other(u,v)
 cyc=[u,x,v,l]
 choices=[m for i,j in zip(cyc,cyc[1:]+cyc[:1]) for m in witnessmenus(i,j)]
 assert len(choices)==20
 for p0,p1 in choose(choices,2):
    for (z,c,t),(w,d,x0) in product(p0,p1):
        assert F(z,c,t) and F(w,d,x0)
        if any({z,w}=={excQ(i),excR(i,j)}for i,j in pairs):continue
        assert t not in tags(w,c) or x0 not in tags(z,d) or any(not tags(z,h)&tags(w,h)for h in A)
print('PASS 6 cycles, 190 pairs each, all choices for q coordinates and for R representatives')
for i in I:
 assert fixed(sk(E(i),A))==fixed(sk(H,A))==0
 assert fixed(sk(B(i),A))==Q(504,41)
 for c in A:
    assert fixed(mass(H,c))==2
    for j in A:
        v=U[j]
        if c!='0':
            assert fixed(F(H,c,v))== (Q(2,3)if j not in ('0',c)else 0)
            target=Q(3,2)if j=='0' else (Q(0) if j==c else Q(5,6))
            check((1,F(E(i),c,v)),(Q(41,112),F(B(i),c,v)),(-target,unit))
        elif j!='0':
            check((1,F(E(i),c,v)),(Q(41,112),F(B(i),c,v)),(-Q(5,6),unit),(-Q(2,3),rho[j]))
        for z0,u0 in [(J1,Q(56,5)),(J2,Q(3))]:
            assert fixed(F(z0,c,v))==u0*(j!=c)
 assert fixed(sk(J1,A))==Q(56,5) and fixed(sk(J2,A))==12
assert Q(5,112)*Q(56,5)+Q(1,3)*3==Q(3,2)
assert Q(5,112)*Q(56,5)+Q(1,3)*12==Q(9,2)
print('PASS G(H), G(V), J and Jprime and the two uniform coefficients')
def loc(i,p,h):return word(i,U[p].replace(h,''))
def local(i):return {(S,y(i,p))for p in U[i]}|{(P,loc(i,p,h)) for p,h in choose(U[i],2)}
def Z(i,p):
 s,t=NT[i] if p=='0' else (MT[i][p],MT[i][p]+1)
 return (s,p),(t,p)
off54=base22|{z for i in I for p in U[i]for z in Z(i,p)}
assert len(off54)==54
for i in I:
 for z in off54:
    if local(i)&sp(z):
        assert z in {E(i),Dt(i)}|{L(i,j)for j in other(i)}|{L(j,i)for j in other(i)}|{v for p in U[i]for v in Z(i,p)}
 assert all(not sp(br)&local(i)for br in HB|uniform)
 for p in U[i]:
    z0,z1=Z(i,p)
    assert not edges(z0) and not edges(z1)
    for c in A:
        for v in U.values():check((56,F(z0,c,v)),(41,F(z1,c,v)),(-Q(224,3),F(J2,c,v)))
    check((56,sk(z0,A)),(41,sk(z1,A)),(-Q(224,3),sk(J2,A)))
    for h in comp(i,p):
        w=loc(i,p,h)
        assert fixed(delta(E(i),w))==3
        check((1,Mhat[i,p][w]),(56,delta(z0,w)),(41,delta(z1,w)))
        check((56,sk(z0,y(i,h))),(41,sk(z1,y(i,h))),(-336,unit))
        for r in comp(i,p)-{h}:
            t=next(iter(comp(i,p)-{h,r}))
            check((1,Mhat[i,p][w]),(1,Mhat[i,p][loc(i,p,r)]),(-168,unit),(-280,sk(z0,y(i,p))),(-205,sk(z1,y(i,p))),(-123,ps(z1,U[p])),(-123,ps((z1[0],t),loc(i,p,t))))
    for z in [z0,z1,E(i)]:
        for b in big:
            subset=sp(z)&sp(b)&local(i)
            if subset:assert any(subset<={(S,y(i,h))}|{(P,loc(i,h,t))for t in comp(i,h)}for h in U[i])
print('PASS 16 Z identities, all 96 ordered pair slacks and ordinary private intersections')
for i in I:
 stars={p:{loc(i,p,h)for h in comp(i,p)}for p in U[i]}
 blockset=set.union(*stars.values())
 for b in big:
    assert any(footprint(b)&blockset<=star0 for star0 in stars.values())
 for z in sub:
    touched=agg[z][1].keys()&X3
    here=touched&blockset
    if len(here)>=2:
        assert any(here<=v for v in stars.values())
        if not here<=stars['0']:assert not touched-blockset
 for j in other(i):
    assert not footprint((K[j]+2,i))-blockset
    assert not footprint((K[j],i))-blockset-star[j]
    assert not set(C[i,j])-blockset-star[j]
    assert all(fixed(C[i,j].get(n(i,t),{}))==336*(t==j) for t in other(i))
    assert fixed(C[i,j].get(a(i,j),{}))==0
    assert all((S,y(i,j)) not in sp((K[t],h))for h,t in pairs if (h,t)!=(i,j))
    assert all(not ((S,y(i,j))in sp(b) and edges(b))for b in uniong(sub))
    assert all(not (q[j] in tags(b,S))or (edges(b)<=star[j])for b in big)
print('PASS 854 individual support restrictions, 251 graph restrictions, C lifts and mixed coordinates')
for i,p in pairs:
    x,l=other(i,p)
    for z in [L(i,p),L(p,i)]:
        check((1,sk(z,y(i,'0'))),(Q(1,3),sk((z[0]-1,z[1]),y(i,'0'))),(-2,unit))
        assert not sp(z)&{(S,y(i,p)),(P,n(i,p)),(P,a(i,x)),(P,a(i,l))}
        assert fixed(sk(z,y(i,x)))==fixed(sk(z,y(i,l)))==2
    assert not sp(L(x,i))&sp(L(l,i))&{(P,a(i,x)),(P,a(i,l))}
    for z in [E(i),*Z(i,p)]:
        for v in [a(i,x),a(i,l),n(i,p)]:
            for t in tags(z,S):
                if v in {word(*r)for r in choose(t,4)}:assert (S,t)in local(i)
    for z in [(K[p]+u0,i)for u0 in (2,3,4,5)]:
        assert not (footprint(z)-{a(i,x),a(i,l),n(i,p)})
print('PASS L sigma0 upper bound via 24 auxiliary branches, all off-axis exclusions for the singleton lemma')
