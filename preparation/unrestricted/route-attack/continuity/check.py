"""One-process exact boundary checks. Standalone cost of all universal proofs is analytic."""
from pathlib import Path
from fractions import Fraction as F
import runpy
import hashlib
if not __debug__:raise SystemExit('assertions required')
parent=Path(__file__).resolve().parents[1]/'independent.py'
assert hashlib.sha256(parent.read_bytes()).hexdigest()=='9581f4469e49549fc5250459e8f66a7c5081dde7d361ba5d3d641b2d6db98a6f'
base=runpy.run_path(str(parent))
I,X,M,Q,packed,data,changing=[base[k] for k in ('I','X','M','Q','packed','data','changing')]
h,l,a,t=3,4,2,1
left,cut,right=F(1,4),F(1,2),F(1)
def law(s):
    q=(F(0),F(0),s,1-s)
    v=data(3,q)
    assert v[l,h]==6 and v[l,a]==2+4*s and v[a,t]==2*s
    assert v[l,t]==18-4*s and v[t,l]==4*s and v[a,l]==16-4*s and v[t,a]==18-2*s
    return q,v
def branch(s,z):
    q,v=law(s)
    assert left<=s<=right and z in (0,1)
    y=4*s-1
    W=F(3)
    w={(l,a):y,(l,t):W-y,(a,l):W-y+1,(a,t):y-z,(t,l):y,(t,a):W-y+z}
    ok=all(0<=m<=v[e] for e,m in w.items())
    assert ok==((not z and s<=cut) or (z and s>=cut))
    if not ok:return None
    w.update({(h,i):v[h,i] for i in I if i!=h})
    mid={i:('m',i) for i in I}
    if z:mid[a],mid[t]=mid[t],mid[a]
    mid.update({('z',i):('z',i) for i in I[1:] if i!=h})
    out=packed((h,q),v,w,mid)
    for i in (l,a,t):
        mass=out[M[i]][mid[i]]
        assert mass==F({l:7,a:8-z,t:7+z}[i],123)
        assert out[Q[h]][mid[i]]==F(41,184)*mass
    return out
for s in (left,F(3,8),cut,F(3,4),right):
    for z in (0,1):
        obj=branch(s,z)
        if obj:
            print('s',s,'z',z,'T(M_a) shared *123',*[str(123*obj[M[a]].get(('m',j),0)) for j in (a,t)])
borders=[branch(left,0),branch(cut,0),branch(cut,1),branch(right,1)]
assert changing(borders)=={X[i] for i in I}|{M[a],M[t]}
assert not changing([borders[1],borders[2]])-{M[a],M[t]}
assert borders[1][Q[h]]==borders[2][Q[h]]
for n in (1,2,3,7,10**3,10**12):
    s1,s2=cut-F(1,4*n),cut+F(1,2*n)
    u,v=branch(s1,0),branch(s2,1)
    assert branch(s1,1) is None and branch(s2,0) is None
    assert u[Q[h]]==v[Q[h]]==borders[0][Q[h]]
    jump=sum(abs(u[M[a]].get(('m',j),0)-v[M[a]].get(('m',j),0)) for j in (a,t))
    assert jump==F(15,123)
    print('n',n,'distance in s',s2-s1,'L1 jump on shared pair for canonical construction',jump)
print('PASS: closed endpoint pieces, both seam choices, common Q_h, opposite roles on converging tails')
