"""Finite equalities used when the sole non-r block has type o."""
from pathlib import Path
import os,runpy,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
ctx=runpy.run_path(str(Path(__file__).parent.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items() if not k.startswith('__')})
beta=Q(69,56)
gam=Q(41,336)
for j,i in permutations(I,2):
    y=sub(i,j)
    assert y in {v for c,v in sp[R(j,i)]if c==-1}
    assert all(S(R(j,l),y)=={} for l in notin(j,i))
    assert all(S(R(l,i),y)=={} for l in notin(j,i))
    assert all(P(R(j,i),n(i,l))=={} for l in notin(i,j))
    assert all(P(R(j,l),n(i,j))=={} for l in notin(i,j))
    assert all(P(R(l,i),n(i,j))=={} for l in notin(i,j))
    assert P((K[j],i),n(i,j))=={}
    assert (foot(R(j,i))-shared)<=edges(i)
    for l in notin(i):
        assert {t for c,t in sp[R(j,i)]if c==-1 and n(i,l) in set(combinations(t,4))}==({y} if l==j else set())
    assert S(R(j,i),A)=={}
    print('PASS supports R',j,i)
for j,i in permutations(I,2):
    # Each implication tested against a fresh basis ignoring all other pairs.
    base=face['Basis']()
    base.by=basis.by.copy()
    base.pos=basis.pos.copy()
    y=sub(i,j)
    assumptions=[S((K[j]+b,i),y)for b in (2,3,4,5)]
    base.fill(assumptions,ignore=(-1,))
    assert not base.reduce(lin((gam,S((K[j],i),y)),(-1,unit)))
    assert not base.reduce(lin((beta,S(R(j,i),y)),(-9,unit)))
    assert not base.reduce(lin((beta,proj(R(j,i),n(i,j))),(-9,unit)))
    print('PASS sigma',j,i)
print('PASS all type o checks')
for j,i in permutations(I,2):
    for k in notin(i):
        assert not P((K[k],i),n(i,j))
        for t in (2,3,4,5):
            z=(K[k]+t,i)
            assert not (foot(z)&shared)
            assert not any(P(z,n(i,p))for p in notin(i))
            assert all(not S(z,sub(i,p)) for p in notin(i,k))
        for a in notin(i,k):
            assert not P((K[k],a),n(i,j))
        assert not P(B(k),n(i,j))
    assert not P(B(i),n(i,j))
    assert not P((K[j]+1,0),n(i,j))
print('PASS n carrier disjointness')
src=runpy.run_path(str(Path(__file__).parent.parent/'slicelower'/'transfer.py'))
for z in src['sel']:
    if set(src['rows'][z][1])&shared:
        assert not any(n(i,j) in src['rows'][z][1] for i,j in permutations(I,2))
print('PASS selected graphs exclude n plus shared',len(src['sel']))
