"""Finite local support tests for the one-zero replacement witness."""
from pathlib import Path
import runpy
globals().update(runpy.run_path(str(Path(__file__).resolve().parents[1]/'tight'/'check.py')))
for i,x,k,l in permutations(I):
    ab=L(i,x)
    special=w(0,i,i,x,x)
    eq((1,S(ab,special)),(-2,one))
    eq((1,P(ab,a(i,x))),(-2,one))
    assert {t for t in (base2|{H,*map(B,I)}) if S(t,special)}=={ab,L(x,i)}
    assert not S(L(i,k),special)
    assert {t for t in I if any(S(ab,y(t,j))for j in I if j!=t)}=={i,x}
    for b0 in covered:
        if not S(b0,special):continue
        support0=sp(b0)&sp(ab)
        assert not any(key in support0 for key in [(-2,n(i,k)),*((-1,w(*n(i,k),t))for t in A)]),(b0,ab,support0)
        assert {key for key in support0 if key[0]==-1 and a(i,x) in {key[1][:r]+key[1][r+1:] for r in range(5)}}=={(-1,special)},(b0,support0)
print('PASS one-zero alternative S_0iixx, all 24 permutations and all intersections with 846 pure branches')
for i,x in permutations(I,2):
    target={a(i,t) for t in I if t!=i}|{n(i,j) for j in I if j!=i}|{a(x,t)for t in I if t!=x}|{n(x,j) for j in I if j!=x}
    assert {v for v in X30-D if delta(L(i,x),v)}<=target
    assert {ab for ab in base2|{H,*map(B,I)} if S(ab,w(0,i,i,x,x))}=={L(i,x),L(x,i)}
for d0 in range(5):
    for k0 in range(d0,5):
        for b0 in range(k0-d0+1):
            t=2*k0-d0-b0
            assert (b0+1)//2+t//2>=k0-(d0+1)//2
            assert (b0+1)//2+(t+1)//2>=k0-d0//2
            for h0 in range(7):
                for z0 in range(8):
                    if h0+z0<3:continue
                    if k0 and h0<2:continue
                    if k0 and h0==2 and z0<2:continue
                    if k0==4 and h0==2 and z0<3:continue
                    for e0 in range(4-k0,9):
                        val=146+e0+h0+(b0+1)//2+23+max(7+t//2,6+(t+1)//2+z0)
                        assert val>=179+h0+(e0+k0-4)+max(1-(d0+1)//2,z0-d0//2)
                        if d0==0 and (k0>0 or h0>=3 or h0+z0>=4 or e0>=5):assert val>=183
                        if d0<=1 and h0+z0>=4:assert val>=183
print('PASS local supports and arithmetic of conditional bounds, including one-zero mixed defects')
for ab in unif: print('uniform',ab,sp(ab))
for i in I:
    unit={n(i,j) for j in I if j!=i}|{a(i,j) for j in I if j!=i}
    for v in X30:eq((1,delta(E[i],v)),(-3*int(v in unit),one))
    print('E',i,sp(E[i]))
print('PASS E_i projected n,a rows')
assert all(sp(ab)=={(-1,A)} for ab in unif)
for i in I:
    unit={n(i,j) for j in I if j!=i}|{a(i,j) for j in I if j!=i}
    for v in X30-D:
        eq(*((1,C[i,j].get(v,{})) for j in I if j!=i),(-336*int(v in unit),one))
    assert {v for v in X30 if delta(E[i],v)}==unit
for A1 in powerset(I):
    for A2 in powerset(I):
        assert any(not any(j in J and i not in J for J in (A1,A2)) for i,j in permutations(I,2))
print('PASS uniform S,P supports, C-sum coordinates and impossibility of two external q-labels for all directed pairs')
for i,x in permutations(I,2):
    print('Kx+2',x,i,'d',tags0 if (tags0:=[v for v in D if delta((K[x]+2,i),v)]) else 'absent')
    assert all(not delta((K[x]+2,i),v)for v in D)
