"""Independent finite premises for the plateau at epsilon <= 2/3.
Reads common data and the existing rank face, not the proof under review.
"""
from pathlib import Path
import runpy, os, sys
from fractions import Fraction as Q
assert __debug__
wd6=Path(__file__).resolve().parent
env6=runpy.run_path(str(wd6.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env6.items() if not k.startswith('__')})
gamma6,omega6=Q(45,112),Q(15,112)
def seventh():
    # For 012340 and each other 6-prefix intersect all permissible
    # seventh-stop outputs over the unseen symbol.  An upper support is enough.
    can=[set(Y) for _ in range(179)]
    states=set()
    for seq in Y:
        for c in A:
            pref=(*seq,c)
            counts=[Counter(combinations(word(*pref,g),5)) for g in A]
            cmin=counts.pop()
            for row6 in counts:cmin&=row6
            assert sum(cmin.values())==6+int(len(set(pref))==5)
            for s6,w6 in mu(pref).items():
                assert w6>0
                can[s6].intersection_update(cmin)
                states.add(s6)
            if pref==(0,1,2,3,4,0):base=mu(pref);target=cmin
    for i in I:
        assert can[K[i]]=={skip(i)}
        assert [s6 for s6 in base if skip(i) in can[s6]]==[K[i]]
        assert target[skip(i)]==1 and base[K[i]]==82
        assert Q(56*672,21*82)==Q(896,41)
    print('PASS 630 six-prefix classes, exact seventh stop with optimal reads, all K weights conditional on this premise')
def graph():
    for v in I:
        for hist in cand:
            contacts=X30&set(combinations(hist,4))
            loc=contacts&edges(v)
            has_a=any(a(v,i) in loc for i in notin(v))
            if has_a and len(loc)>1:assert contacts==loc
            if contacts&shared:
                assert not any(skipmat[hist][sub(v,i)] for i in notin(v))
        assert not (foot(B(v))-shared)
        for t in notin(v):
            assert all(not(foot((K[i],t))&edges(v)) for i in I)
        for i in notin(v):
            s=sub(v,i)
            kk,cc=(K[i],v),(K[i]+2,v)
            assert kk in all854 and cc in all854 and foot(cc)<=edges(v)
            assert foot(kk)<=edges(v)|shared
            for z6 in [kk,cc]:
                assert proj(z6,n(v,i))==lin((-1,S(z6,s)))
                assert not any(proj(z6,n(v,l))for l in notin(v,i))
            for z6 in edges(v):
                if z6 in [n(v,l)for l in notin(v)]:
                    eq((1,C(v,i,z6)),(-int(z6==n(v,i)),unit))
        for z6 in edges(v):
            eq(*((1,C(v,i,z6))for i in notin(v)),(-1,unit))
    print('PASS local n images and total C=1, 251 graph supports, no foreign source at local coordinates')
    for r,t,j,k in permutations(I):
        movers={(-2,V(r,j)),(-2,V(r,k))}
        # The two original movers may contribute to X and Y, never
        # to local coordinates.  No other K row can use both V parts.
        for i in I:
            for p in I:
                if movers<=sp[(K[i],p)]: assert p==t and i in {r,t}
        assert not any(movers<=sp[z]for z in ord54|fm|us)
        assert foot(h(r))<=star(r)
        assert not any(req<=sp[(K[i],p)] for req in [{(-2,v)for v in star(r)}] for i,p in product(I,I))
    print('PASS compressed supports, h star, all three changes exclude both movers on all K rows')
def finite():
    for i,s in permutations(I,2):
        z=R(i,s)
        g=(W[i],s); c=(K[i]+2,s); p=(K[i],s)
        sig=sub(s,i)
        eq((beta,P(z,U[i])),(-beta,P(Qb(i),U[i])),(-Q(47,8),unit),
           *((gamma6/4,P((K[i]+h0,s),U[i]))for h0 in (3,4,5)),
           (omega6/4,S(g,sig)),*((omega6/4,P(g,a(s,l))) for l in notin(i,s)))
        eq((beta,P(z,U[i])),(-beta,P(Qb(i),U[i])),(2,unit),(beta,S(z,sig)),
           *((-gamma6,P(c,a(s,l))) for l in notin(i,s)),
           *((omega6,P(g,a(s,l))) for l in notin(i,s)))
        eq((beta,S(z,sig)),(-omega6,S(g,sig)),(-alpha,S(p,sig)))
        eq((alpha,S(p,sig)),(gamma6,S(c,sig)),(-9,unit))
        eq((alpha,S(B(s),skip(i))),(-beta,S(z,skip(i))),(beta,S(Qb(i),skip(i))))
        eq((alpha,S(B(s),skip(i))),(alpha,S(p,skip(i))),(-9,unit))
        assert {(b0,y)for b0,y in set.intersection(sp[(K[i],0)],*(sp[R(i,l)]for l in notin(i))) if b0<0}=={(-1,skip(i)),(-2,U[i])}|{(-2,y)for y in star(i)}
        for l in notin(i,s):
            assert proj(c,a(s,l))==lin((3,P(c,a(s,l))),(-1,S(c,sig)))
            assert g in all854 and foot(g)<=edges(s)
            assert proj(g,a(s,l))==lin((3,P(g,a(s,l))),(-1,S(g,sig)))
            assert not proj(g,n(s,l))
    print('PASS 47/8 bound, local c and w supports, skip and slack balances, actual D supports')
    for r,t,j,k in permutations(I):
        # Work with R shares directly. Loss_i = k_a + w_a + 4/3 R_skip.
        # This version uses the equal-star implication on both c_i and w_i.
        z0=B(t); X0=(K[r],t)
        terms=[]
        assert {V(r,j),V(r,k),V(j,k)}=={word(0,0,t,h0)for h0 in notin(t)}
        eq(*((alpha,P(z0,word(0,0,t,h0)))for h0 in notin(t)),
           *((alpha,S(z0,skip(h0)))for h0 in notin(t)),(alpha,fixed(t)),(-18,unit))
        for i,l in ((j,k),(k,j)):
            z=R(i,t); c=(K[i]+2,t); g=(W[i],t); p=(K[i],t)
            xa,ya=a(t,r),a(t,l); sig=sub(t,i)
            terms.extend([(beta,P(z,U[i])),(-beta,P(Qb(i),U[i])),(4*beta/3,S(z,sig)),(alpha,P(p,xa)),(omega6,P(g,xa)),(-gamma6/3,proj(c,ya)),(omega6/3,proj(g,ya))])
            assert not proj(c,n(t,r)) and not proj(g,n(t,r))
            v=V(r,i);dt=dbl(t,l)
            eq((3*alpha,P(X0,v)),(-2*alpha,S(X0,dt)),(3*beta,P(R(r,t),v)),(-2*beta,S(R(r,t),dt)),(-3*beta,P(R(r,i),v)))
        eq(*terms,(-11,unit))
    print('PASS 24 orderings, total 18 at B, transverse X and exact signed identity for 11')
if __name__=='__main__':
    seventh();graph();finite()
