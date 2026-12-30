"""Check support claims in common.tex. Reuse elimination/witness pipeline read-only."""
import runpy, pathlib, os
yc01base=pathlib.Path(__file__).resolve().parents[2]
if not __debug__:raise SystemExit('enable assertions')
print("Independent review start",flush=True)
env=runpy.run_path(str(yc01base/'unrestricted/blind189/verify.py'))
globals().update(env)
print("====== NEW =====",flush=True)
print(sha256((yc01base/'unrestricted/common/common.tex').read_bytes()).hexdigest())

def hit(t,v):return t[:4]==v or v in {t[:k]+t[k+1:] for k in range(5)}
def nonlocal_hits(z,i):
 return {(s,v,fixed(sk(z,s))) for s in tags(z,S) for tt,v in local(i) if tt==P and hit(s,v) and (S,s) not in local(i)}
badpairs=set()
for zz in sorted(off54|HB):
 for ii in I:
    ns=nonlocal_hits(zz,ii)
    if ns: badpairs.add((zz,ii))
for ii in I:
 for pp0 in U[ii]:
    zz=NT[ii] if pp0=='0' else (MT[ii][pp0],MT[ii][pp0]+1)
    bs={loc(ii,pp0,t)for t in comp(ii,pp0)}
    for ss in zz:
        assert footprint((ss,J0))<=bs
        assert not nonlocal_hits((ss,pp0),ii)
 assert not nonlocal_hits(E(ii),ii)
 for jj in other(ii):
    for ab in [(K[jj],ii),(K[jj]+2,ii)]:
        assert all(not ps(ab,n(ii,t)) for t in other(ii))
        assert {(s,n(ii,t))for s in tags(ab,S) for t in other(ii) if hit(s,n(ii,t))}=={(y(ii,jj),n(ii,jj))}
    for br in [L(ii,jj),L(jj,ii)]:
        assert all(v not in {loc(ii,jj,t) for t in comp(ii,jj)} for s,v,f0 in nonlocal_hits(br,ii))
        assert not sp(br)&{(P,loc(ii,jj,tt))for tt in comp(ii,jj)}
        for tt in other(ii,jj):
            assert all(not sk(z,y(ii,tt)) for z in [L(ii,tt),L(tt,ii)])
            assert fixed(sk(br,y(ii,tt)))==2
    for xx,ll in permutations(other(ii,jj)):
        cc=sp(L(xx,ii))&sp(L(ll,ii))
        for tt in comp(ii,jj):
            v=loc(ii,jj,tt)
            assert (P,v) not in cc or tt=='0'
            assert all((S,s) in local(ii) for ss0,s in cc if ss0==S and hit(s,v))
print('PASS all uses of simplified local expression on non-axis positions of strict r, shared R, and auxiliary skip rows')

assert badpairs=={(L(ii,jj),t) for ii,jj in pairs for t in (ii,jj)}
print('Only L in the 59 need the extra terms. Affected branch-block pairs:',len(badpairs))
for ii,jj in pairs:
    xx,ll=other(ii,jj)
    for br in [L(ii,jj),L(jj,ii)]:
        v=a(ii,jj)
        tau2=word('0',ii,ii,jj,jj)
        assert nonlocal_hits(br,ii)=={(tau2,v,Q(2)),(word(ii,ii,jj,jj,xx),n(ii,ll),None),(word(ii,ii,jj,jj,ll),n(ii,xx),None)}
        simplified=sumrows([(3,ps(br,v)),(-1,sk(br,y(ii,xx))),(-1,sk(br,y(ii,ll)))])
        assert fixed(simplified)==2 and fixed(delta(br,v))==-2
        if ii=='1' and jj=='2' and br==L(ii,jj):
           print('L_12 =',br,'block 1 edge 34 =',v, 'P =',fixed(ps(br,v)), 'skips =',sorted((s,fixed(sk(br,s)),1+v.count(next(c for c in A if word(v,c)==s))) for s in tags(br,S) if hit(s,v)))
           print('Truncated D =',fixed(simplified),'True D =',fixed(delta(br,v)))
        for b0 in big:
            cand=sp(br)&sp(b0)
            for tt in other(ii,jj):
                if (S,y(ii,tt)) in cand:
                    assert cand<={(S,y(ii,tt)),(P,U[tt]),(P,n(ii,tt)),(P,a(ii,jj))}
print('PASS exact -2 versus +2 in all 24 cases, restricted pure suppliers unaffected.')
for ii in I:
    for jj in other(ii):
        for br in [B(ii),(K[jj],ii)]:
            v=edge(ii,jj)
            assert not ps(br,v)
            assert {s for s in tags(br,S) if hit(s,v)}=={q[jj]}
            assert sk(br,q[jj])
        assert all(not ((S,y(ii,jj)) in sp(b0) and edges(b0)) for b0 in uniong(sub)|prepared)
        for jj2 in other(ii,jj):
            assert not sk((K[jj2],ii),y(ii,jj))
        for pp0 in U[ii]:
            for br in Z(ii,pp0):assert br in off
assert not set.intersection(*(sp(B(ii)) for ii in I))-{(S,A)}
print('PASS type o single-coordinate supports, W/HB signs and chosen coefficients versus kernel.')
for ii in I:
    block0={w for t,w in local(ii) if t==P}
    for v in X3:
        assert fixed(delta(E(ii),v))==(3 if v in block0 else 0)
    for pp0 in U[ii]:
        za,zb=Z(ii,pp0)
        sa,sb=(za[0],J0),(zb[0],J0)
        for v in X3:
            check((56,delta(za,v)),(41,delta(zb,v)),(56,delta(sa,v)),(41,delta(sb,v)))
        assert all(not (footprint(br)-block0) for br in (za,zb,sa,sb))
        assert not nonlocal_hits(za,ii) and not nonlocal_hits(zb,ii)
        for br in (za,zb,E(ii)):
            for purebr in big:
                common=sp(br)&sp(purebr)
                if common&local(ii):
                    assert any(common & local(ii) <= {(S,y(ii,t))}|{(P,loc(ii,t,r))for r in comp(ii,t)} for t in U[ii])
    assert not footprint(E(ii))-block0
    assert not footprint(Dt(ii))-block0
    assert not nonlocal_hits(Dt(ii),ii)
    for jj in other(ii):
        for br in [(K[jj]+b1,ii) for b1 in range(3,6)]:
            assert footprint(br)<={loc(ii,jj,t)for t in comp(ii,jj)}
print('PASS 16 full 30-coordinate identities for Z and M (including entries away from the star), E_i, D_i and confined pure witnesses.')
