"""Additional 854-branch support checks and budget arithmetic."""
from pathlib import Path
src=Path(__file__).resolve().parent
exec((src/'additional.py').read_text())
extra={(K[i]+1,-1) for i in I}|{(K[i]+2,0) for i in I}
assert extra<=pure-covered and len(extra)==8
allpure=covered|extra
for i,j,k,l in permutations(I):
    for ab in extra:
        if (-1,y(i,j)) in by[ab]:
            allowed={(-1,y(i,j)),(-2,U[j]),(-2,a(i,k)),(-2,n(i,j))}
            assert sp(L(i,k))&by[ab]<=allowed
    assert all(not S(ab,w(0,i,i,k,k)) for ab in extra)
    assert not (sp(E[i]) & (sp(E[j])|sp(DD[j])|sp(L(j,k))|sp(H)|sp(B(j))|sp(B(i))|sp((22,4))|sp((75,-1))))
    assert not S(E[i],y(j,k))
    assert not S(E[i],w(0,i,i,k,k))
print('PASS supports on 854 pure branches, added E marker support disjointness')
for num in range(1,5):
    for single in range(num+1):
        for missed in range(5-num):
            d0=2*num-single+missed
            for z0 in range(8):
                for h0 in range(2,7):
                    if h0==2 and z0<2+(num==4):continue
                    for slack in range((single+1)//2,9):
                        val=146+(4-num)+h0+slack+23+max(7+d0//2,6+(d0+1)//2+z0)
                        if val>183:continue
                        if d0%2==0 and single+missed>0 and val<146+(4-num)+h0+slack+23+7+d0//2+z0:
                            assert 146+(4-num)+h0+slack+23+7+d0//2+z0>183
                            continue
                        assert val==183
                        if z0==0:
                            assert h0==3 and slack==(single+1)//2 and missed<=1
                        else:
                            assert h0+z0==4 and not single and not missed and not slack
print('PASS equality cases for 184+eta when k>0 and no two-zero defect')
def footprint(ab):
    return ({v for c,v in sp(ab) if c==-2}|{v[:t]+v[t+1:] for c,v in sp(ab) if c==-1 for t in range(5)})&X30
for ab in allpure:
    assert any(footprint(ab)&D<=star[j] for j in I)
    for j in I:
        if S(ab,q[j]):
            assert footprint(ab)&D<=star[j]
            assert not any(S(ab,q[r])for r in I if r!=j)
for ab in FMN|set(E.values()):
    assert not footprint(ab)&D
for ab in {H,*map(B,I)}:assert footprint(ab)<=D
for i,j in permutations(I,2):
    ab=K[j],i
    assert ab in covered and (K[j]+2,i)in covered
    assert not footprint((K[j]+2,i))&D
    assert footprint(ab)&D<=star[j]
    assert delta(ab,V(i,j))=={k:-1 for k in S(ab,q[j])}
    assert all(not S(ab,q[r]) for r in I if r!=j)
selected=set()
for z in good:
    sy,py=rows[z]
    foot0=set(py)&X30
    if len(foot0&D)>1 and not foot0<=D:continue
    selected.add(z)
    assert any(foot0&D<=star[j] for j in I)
    if len(foot0&D)<=1:
        assert not set(q.values())&set(sy)
vis=set()
for b,z,mu in g0:
    if z not in selected:continue
    for s,weight in mu:
        for t in (b,-1):
            ab=s,t
            if ab not in by:continue
            vis.add(ab)
            assert ab in covered and footprint(ab)<=set(rows[z][1])
assert len(selected)==251 and rankmod(rows[z][0]for z in selected)==125 and len(vis)==726
print('PASS modified split, no S_q on single-edge graphs, 251 histograms, 726 branches, 125 pivots')
kk0=set()
for h0 in range(7):
    for z0 in range(9):
        if h0+z0<3:continue
        for slack in range(9):
            for missed in range(5):
                val=150+h0+slack+23+max(7+missed//2,6+(missed+1)//2+z0,7+missed//2+z0 if missed else 0)
                if val<=183:
                    kk0.add((h0,z0,slack,missed))
                    assert missed<=1
                    if h0==0:continue
                    if h0==2 and z0==1:continue
                    if h0==1 and slack>0:assert z0==2 and not missed
                    else:assert slack==0
                    if h0==3:assert z0<=1 and not(z0 and missed)
                    if h0==2:assert z0<=2 and not(z0==2 and missed)
                    assert 1<=h0<=3
print('PASS budget when k=0', sorted(kk0))
