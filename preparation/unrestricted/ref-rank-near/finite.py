"""Finite equalities, selected suppliers at L, and consequences used in plateau.tex.
Reuses exact exposed-face equations. Run from unrestricted with
python3 -IBS ref-rank-near/finite.py
"""
from pathlib import Path
from hashlib import sha256
import os,runpy
assert __debug__
location=Path(__file__).resolve().parent
paper_dir=location.parent
baseline=runpy.run_path(str(paper_dir/'beyond-six/check.py'))
for f in ['seven','graph_checks','row_checks','census']:
    baseline[f]()
# Reuse the one loaded basis, keeping the data and assertions unchanged.
sixcode=(paper_dir/'beyond-six/six.py').read_text()
section=sixcode[sixcode.index('def face():'):sixcode.index('if __name__')]
exec(compile(section,'beyond-six/six.py','exec'),baseline)
for f in ['face','weights','counting','scalars']:
    baseline[f]()
globals().update({key:value for key,value in baseline.items() if not key.startswith('_')})
# For every physical sigma_p on L_rq used by a selected label, intersect
# L_rq with every permitting selected branch. The support at a_x gives
# exactly -sigma_p, while the entry at n_p is at least -sigma_p.
for r,p,q,x in permutations(I):
    sigma=(-1,sub(r,p))
    branch=L(r,q)
    eq((1,S(branch,sigma[1])),(-2,unit))
    matches=[z for z in all854 if sigma in sp[z]]
    assert matches
    targets={sigma,(-2,U[p]),(-2,n(r,p)),(-2,a(r,q))}
    for z in matches:
        common=sp[branch]&sp[z]
        assert common<=targets,(r,p,q,x,z,common-targets)
        assert not {c for c in combinations(sigma[1],4)if c in X30}-edges(r)
        assert a(r,x) in set(combinations(sigma[1],4)) and n(r,p) in set(combinations(sigma[1],4))
        assert word(*a(r,x),q)==sigma[1] and word(*n(r,p),0)==sigma[1]
        assert not a(r,x).count(q) and not n(r,p).count(0)
    # Private entries on other blocks cannot occur in a block-r column.
    assert not local(r)&(sp[J]|sp[Jp])
    for i in notin(r):
        for v in U[i]:
            for z in Z(i,v):
                assert not local(r)&sp[z]
print('PASS oriented private-row disjointness and 24 positive sigma_p witnesses on L_rq, exact selected support')
# Verify the stronger sequestering of the root terms as an identity.
for jj in range(6):
    uj,uk,zj,zk,vpair,extra=(int(ii==jj)for ii in range(6))
    vn=zj+zk+vpair+extra
    gap=uj+uk-zj-zk
    assert 2*gap-uj-uk+vn==gap+vpair+extra
# Verify all coefficient reductions, including the two occurrences of the skip.
for jj in range(4):
    one,n0,w0,v0=(int(ii==jj)for ii in range(4))
    zeta=one+v0-n0
    wp=w0-one-zeta
    assert n0+w0-wp+2*one==4*one+v0 and n0+zeta-2*one==-one+v0
assert -52-24-9-12==-97
lo=Q(41,4)
assert 12-5*lo/6< Q(7,2) and lo-Q(7,2)>6
assert 3*lo-8>(lo+7)/2 and 2*lo-5>0 and 3*lo/2-3>0
assert 1175**2-4*104*1116==916369 and 104*lo**2-1175*lo+1116<0
assert Q(279,8)-25-Q(47,8)==4
assert (Q(279,8)+8*lo-108)/2==Q(71,16)>4
assert (8*13,-8*112-279,279*4)==(104,-1175,1116)
print('PASS retained terms, signed pair bound, and rank threshold 104 D^2 - 1175 D + 1116')
# Check the original argument also on the new box by exact constants.
low=Q(1031,100)
for eps in [Q(5,6),Q(8,9)]:
    beta0=1+eps
    assert (eps+Q(1,3))/2<=Q(11,18)
    assert Q(15,2)/low<Q(3,4)
    assert -eps/(2*beta0)>-Q(1,4)
    assert 2-Q(1,4)-Q(11,18)-Q(3,4)>0
    assert 3*low-8>21*beta0/2
    assert Q(3,1)*low/2>3
    floor=low*(3+10*(low-10)/(low-4))
    assert floor+8*low-98>20
    print('PASS original box adapted to',eps,'old individual floors',floor-25-Q(47,8),(floor+8*low-109)/2,'new t floor',(floor+8*low-108)/2)
# Ranks at the weak endpoint, including the case of one vanishing weight.
tested=0
for x in [1,2,3]:
    endpoints={1,2,3}-{x}
    for size in [1,2]:
        for pos in combinations(endpoints,size):
            pos=set(pos)
            for mask in range(8):
                outside={i for i in [1,2,3] if mask>>(i-1)&1}
                bound=5-len(outside)+len(outside|pos)+int(len(outside)>=2)
                if bound<=5:
                    assert outside==pos and size==1 and bound==5
                if size==2:
                    assert bound>=6
                    assert bound+len(outside&pos)>=7
                tested+=1
print('PASS',tested,'one-a incidence patterns at equality and above, including the second direction from L')
for file in ['shorter-q/endpoint.tex','common/common.tex','shorter-q/sensitivity.tex','shorter-q/rank.tex','beyond-six/six.py','beyond-six/check.py','stop-seven/plateau.tex']:
    print(sha256((paper_dir/file).read_bytes()).hexdigest(),file)
