"""Finite tests for collapsing the pure pair at width 187 and the axes condition."""
from pathlib import Path
assert __debug__
import runpy
here0=Path(__file__).resolve().parent
src0=runpy.run_path(str(here0/'transfer.py'))
globals().update({k:v for k,v in src0.items()if not k.startswith('__')})
for r0 in I:
    allv={(-2,v)for v in star[r0]}
    sq=(-1,q[r0])
    for s in I:
        for i in I:
            assert not (allv<=sp((K[s],i)))
    assert not any(allv<=sp(z) for z in ordinary-{H})
    assert not any(len(allv&sp(z))>=2 for z in FMN|uonly)
    assert all(len(allv&sp((K[s],i)))<=1 for i in {r0}for s in I)
    for i in set(I)-{r0}:
        focus=(-2,V(r0,i))
        assert not any(focus in sp((K[s],i)) for s in I)
        # Equation giving an S_(0U_r) direction in addition to the 6 physical D.
        eq((Q(41,336),S((K[r0],i),q[r0])),(Q(41,336),S(B(i),q[r0])),(-1,one))
        assert not S(B(r0),q[r0])
        assert all(not S((K[s],r0),q[r0])for s in I)
        assert all(not S((K[s],i),q[r0])for s in set(I)-{r0,i})
    hits={z for z in sel if q[r0] in rows[z][0] or len(set(rows[z][1])&star[r0])>=2}
    assert hits=={w(0,0,0,0,*sorted(set(I)-{r0}))}
    assert ctx['rankmod'](rows[z][0]for z in sel-hits)==124
    print('PASS deleted graph',r0,sorted(hits),'rank 124')
print('PASS every K source excludes all three V, unaffected sources and ordinary S identities')
for r0 in I:
    allv={(-2,v)for v in star[r0]}
    for t0 in set(I)-{r0}:
        pair=allv-{(-2,V(r0,t0))}
        assert not any(pair<=sp(z) for z in ordinary-{H,*map(B,I)})
        assert {(s,i)for s in K.values() for i in I if pair<=sp((s,i))}=={(K[r0],t0),B(t0)}
        assert sp((K[r0],t0))&sp(h(r0))==pair|{(-1,q[r0]),(-2,U[r0])}
        assert sp(B(t0))&sp(h(r0))==pair|{(-1,q[r0])}
        assert sp((K[r0],t0))&sp((K[r0]+1,0))==pair|{(-1,q[r0]),(-2,U[r0])}
        assert sp(B(t0))&sp((K[r0]+1,0))==pair|{(-1,q[r0])}
        assert not any(pair<=sp(z) for z in centres if z[0]not in K.values())
    g=w(0,0,0,0,*sorted(set(I)-{r0}))
    assert any(sp(z)==sp((K[r0]+1,0))&{(c,t)for c,t in sp((K[r0]+1,0))if c<0}for z in graphs)
print('PASS all 12 affected pairs K,B and full graph support')
