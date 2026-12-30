"""Finite local premises for the independent d proof. One exact interpreter process.
Run in the directory of this file with python3 -IBS check.py.
The all-real sign and dimension arguments are discussed in shorter-q/rank.tex.
"""
from pathlib import Path
import runpy, os, sys, platform
from hashlib import sha256
if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.no_site):
    raise SystemExit("use python3 -IBS check.py")
dest=Path(__file__).resolve().parent
src=dest.parent
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
for path in ('blind184/verify.py','common/common.tex','terminal-exact/terminal.tex','shorter-q/rank.tex','shorter-q/sensitivity.tex'):
    print(sha256((src/path).read_bytes()).hexdigest(),path,flush=True)
ref=runpy.run_path(str(src/'blind184'/'verify.py'))
for name in 'A B C D Dt E F H I J0 J1 J2 K L Mhat MT NT P Q Rt S U X X3 a agg base22 big cell check choose delta edge edges excP excQ excR fixed footprint n off pairs permutations product ps q rank sk sp star sub sumrows support tags tuples unit word y'.split():
    globals()[name]=ref[name]
print('Independent checks start',flush=True)
beta=Q(69,56)
def loc(i,p,t):return word(i,U[p].replace(t,''))
def ans(i):return {(S,y(i,p)) for p in U[i]}|{(P,loc(i,p,t)) for p,t in choose(U[i],2)}
def Z(i,p):
    u,v=NT[i] if p=='0' else (MT[i][p],MT[i][p]+1)
    return ((u,p),(v,p))
def touch(sets):
    return X3&({w for t,w in sets if t==P}|{w[:r]+w[r+1:] for t,w in sets if t==S for r in range(5)})
def bare(i):return {v for t,v in ans(i) if t==P}
def other(*rr):return set(I)-set(rr)
def locstar(i,p):return {loc(i,p,t)for t in set(U[i])-{p}}
def sigma(i,p):return S,y(i,p)
def check_X(combo):
    check(*((w,sk(z,A))for w,z in combo))
    for c,t in product(A,repeat=2):
        check(*((w,F(z,c,U[t]))for w,z in combo))
off54 = base22|{z for i in I for p in U[i]for z in Z(i,p)}
assert len(off54)==54 and off54<=off and all(not edges(z)for z in off54)
for i in I:
    assert {z for z in off54 if sp(z)&ans(i)}<={E(i),Dt(i)}|{L(i,p)for p in other(i)}|{L(p,i)for p in other(i)}|{z for p in U[i] for z in Z(i,p)}
    assert all(any(footprint(z)&bare(i)<=locstar(i,p)for p in U[i])for z in big)
    for p in U[i]:
        za,zb=Z(i,p)
        check_X([(56,za),(41,zb),(-Q(224,3),J2)])
        assert all((u,J0)in big and footprint((u,J0))<=locstar(i,p)for u,_ in (za,zb))
        for t in set(U[i])-{p}:
            v=loc(i,p,t)
            ma=Mhat[i,p][v]
            check((1,ma),(56,delta(za,v)),(41,delta(zb,v)))
            check((1,ma),(168,ps(za,v)),(123,ps(zb,v)),(-336,unit),(-56,sk(za,y(i,p))),(-41,sk(zb,y(i,p))))
            check((56,sk(za,y(i,t))),(41,sk(zb,y(i,t))),(-336,unit))
            for w in set(U[i])-{p,t}:
                h,=set(U[i])-{p,t,w}
                check((1,ma),(1,Mhat[i,p][loc(i,p,w)]),(-168,unit),(-280,sk(za,y(i,p))),(-205,sk(zb,y(i,p))),(-123,ps(zb,U[p])),(-123,ps((zb[0],h),loc(i,p,h))))
        for z in (za,zb,E(i)):
            assert footprint(z)<=bare(i)
            assert all(not touch({a0}) for a0 in sp(z)-ans(i))
            for b0 in big:
                common=sp(z)&sp(b0)&ans(i)
                assert any(common<={sigma(i,t)}|{(P,g)for g in locstar(i,t)} for t in U[i])
    for v in bare(i): assert fixed(delta(E(i),v))==3
print('PASS 54 ordinary supports, 16 Z identities, 48 upper bounds, 96 ordered pair slacks, E and pure stars',flush=True)
for i,p in pairs:
    x,l=sorted(other(i,p))
    check_X([(1,L(p,i)),(1,Dt(p)),(Q(2,3),E(i)),(-Q(5,42),J1),(-Q(2,9),J2)])
    allowed={sigma(i,k)for k in ('0',x,l)}|{(P,n(i,k))for k in (x,l)}|{(P,a(i,p))}
    for z in (L(p,i),L(i,p)):
        assert ans(i)&sp(z)==allowed
        for t in (x,l):
            assert fixed(sk(z,y(i,t)))==2
            # A pure supplier has exactly the claimed restrictions, including ALL other skips.
            for br in big:
                both=sp(br)&sp(z)
                if sigma(i,t) in both:
                    assert both<={sigma(i,t),(P,U[t]),(P,n(i,t)),(P,a(i,p))}
                    assert touch(both)<=locstar(i,t) and (P,loc(i,t,p)) not in both
        # The abbreviated local formula fails on L. Verify a negative control.
        assert fixed(delta(z,a(i,p)))==-2
        approx=sumrows([(3,ps(z,a(i,p))),(-1,sk(z,y(i,x))),(-1,sk(z,y(i,l)))])
        assert fixed(approx)==2
    z=(K[p]+2,i)
    assert z in big and sp(z)=={sigma(i,p),(P,U[p]),(P,a(i,x)),(P,a(i,l))}
    assert footprint(z)==locstar(i,p)
    for t in (x,l):check((1,delta(z,a(i,t))),(-1,delta(z,n(i,p))),(-3,ps(z,a(i,t))))
    check((46,ps(excQ(p),U[p])),(-Q(224,3),unit),(-46,sk(excR(p,i),y(i,p))),(-46,ps(excR(p,i),U[p])),
          *((-5,ps((Rt[p],i),a(i,t)))for t in (x,l)),*((15,ps(z,a(i,t)))for t in (x,l)))
    assert beta*Q(112,69)==2
    assert all((K[p]+r,i) in big and footprint((K[p]+r,i))<=locstar(i,p)for r in (3,4,5))
print('PASS 12 ordered relations, 24 directed local restrictions, 48 sigma demands, 24 wrong truncations rejected, 12 strict-line witnesses',flush=True)
# X includes S_u and F_c(U_t). Restrict the six candidate independent
# directions to S_u, the four coordinates F_0(U_t) for t!=0 and F_1(U_0).
# If the first five coordinates vanish, coefficients of the four C'_t
# coincide and every off-diagonal uniform component is fixed. The sixth
# coordinate then detects the remaining multiple via F_1(U_0) of C'_1.
assert fixed(sk(J1,A))==Q(56,5) and fixed(sk(J2,A))==12
for c,t in product(A,repeat=2):
    if c!=t:
        assert (fixed(F(J1,c,U[t])),fixed(F(J2,c,U[t])))==(Q(56,5),3)
for i in I:
    assert not sk(E(i),A) and not sk(Dt(i),A)
    for c,t in [('0',p)for p in I]+[('1','0')]:
        u=sumrows([(Q(3,4),F(E(i),c,U[t])),(Q(9,8),F(Dt(i),c,U[t]))])
        if i!=c:assert fixed(u)==int(i!=t)
        else:check((56,F(E(i),i,U['0'])),(-23,F(excQ(i),i,U['0'])),(-28,unit))
print('PASS independent rank-six X minor by positive F_1(U_0) of C_1')
# All constraints from the four sigma-zero assumptions are implications
# on the unaveraged original face after their exact affine elimination.
def entail(relations,target):
    assert rank([*relations,unit])==rank(relations)+1
    assert rank([*relations,target])==rank(relations)
for i,p in pairs:
    base=[sk((K[p]+b,i),y(i,p))for b in (2,3,4,5)]
    rp=excR(p,i)
    for vec,c0 in [(sk((K[p],i),y(i,p)),Q(336,41)),(delta(rp,n(i,p)),9/beta)]:
        entail(base,sumrows([(1,vec),(-c0,unit)]))
    assert footprint(rp)<=bare(i)|star[p] and A not in tags(rp,S)
    assert n(i,p) in tags(rp,P)
    for t in other(i):
        assert {w for w in tags(rp,S) if n(i,t) in {word(*cs) for cs in choose(w,4)}}==({y(i,p)} if p==t else set())
        if p!=t:assert n(i,t) not in tags(rp,P)
    assert all(not (y(i,p) in agg[g][0] and D&agg[g][1].keys())for g in sub)
    assert all(not ps(excR(p,t),n(i,p)) and not ps(excR(t,i),n(i,p))for t in other(i,p))
    assert all(not ps(b,n(i,p)) for b in [*map(B,I),*(excP(t)for t in I),*((K[t],h)for t,h in pairs)])
    nhit = sorted(b for b in big if ps(b,n(i,p)) and edges(b))
    assert len(nhit)==3 and all(touch(sp(b)&sp(rp))&D for b in nhit)
    if i=="1" and p=="2":
        assert (17,"4") in nhit and {n(i,p),"0034"} <= tags((17,"4"),P)
        print("Negative control: P_1134 and P_0034 allowed on (17,4)")
    assert all(not sk(b,y(i,p))for b in map(B,I))
    assert all(not sk((K[t],h),y(i,p))for t,h in pairs if (t,h)!=(p,i))
    assert all(not (n(i,p) in agg[g][1] and D&agg[g][1].keys())for g in sub)
print('PASS o identities. No selected graph admits n_j and a shared contact.',flush=True)
for r in I:
    affected={z for z in sub if q[r] in agg[z][0] or star[r]<=agg[z][1].keys()}
    assert affected=={word('000',U[r])}
    assert rank(agg[z][0] for z in sub-affected)==124
    assert all(not star[r]<=tags(z,P) for z in off54|set(map(B,I))|{(K[t]+b,h) for t,h in pairs for b in (0,2,3,4,5)})
    assert touch(sp(excP(r)))<=star[r]
print('PASS four choices of varying star, deleted graph rank 124, no q_r on survivors',flush=True)
# Three foreign contributions are independent modulo V_r. Private Z coefficients
# vanish first, leaving m_j fully incoming nonnegative columns on the triangle.
# A nonzero coefficient s_j would force s_t=-s_j for BOTH t other than j.
profiles=0
for r in I:
    tri=sorted(other(r))
    for coding in product('domr',repeat=3):
        kinds=dict(zip(tri,coding))
        for sig in product((-1,0,1),repeat=3):
            s=dict(zip(tri,sig))
            if not any(sig):continue
            badZ=any(s[i] for i in tri if kinds[i] in 'or')
            badArc=any(s[j] and s[t]!=-s[j] for j,t in permutations(tri,2) if kinds[j] in 'dm')
            assert badZ or badArc,(r,kinds,s)
            profiles+=1
print('PASS independent foreign directions modulo V_r, 4 anchors x 64 type assignments x 26 nonzero sign patterns =',profiles)
# An all-zero pair on jk requires both opposite orderings. With X not a maximum,
# sigma_j on L_ki is external. A pure sigma_l on L_ji follows already.
for mj,mk,ml in product(range(3),repeat=3):
    ext_jk=(mj==min(mj,mk,ml) and mk>mj)
    ext_kj=(mk==min(mj,mk,ml) and mj>mk)
    ext_lj=(ml==min(mj,mk,ml) and mj>ml)
    assert not (ext_jk and ext_kj)
    assert not (ext_jk and ext_lj)
print('PASS all incoming weak orders, no m_l split')
# Check the signed triangle equation on the four scaled generators after
# multiplying by XYZ. Counter keys are monomials, values are exact integers.
from collections import Counter
for row in [(None,None,None),('X','Y',None),('-X',None,'Z'),(None,'Y','Z')]:
    poly=Counter()
    for c0,t,prod in zip((-1,1,-1),row,('YZ','XZ','XY')):
        if t:
            poly[''.join(sorted(t[-1]+prod))]+=c0*(-1 if t.startswith('-') else 1)
    assert not any(poly.values())
print('PASS Delta_jl/Y = Delta_jk/X + Delta_kl/Z on all four generators')
