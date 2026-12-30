"""Verify the finite numerators and a single supporting direction for every cap."""
from pathlib import Path
import runpy
from math import lcm
home=Path(__file__).resolve().parent
F=runpy.run_path(str(home/'fixtures.py'))
env=runpy.run_path(str(home/'scan.py'))
globals().update({k:v for k,v in env.items()if not k.startswith('_')})
def test(cost,P,den):
    assert lcm(*(x.denominator for p in P for x in p))==den
    A=[[sum(p[i-1] for i in S)*den for p in P] for S in subsets]
    assert all(v.denominator==1 for a in A for v in a)
    m=[int(min(a)) for a in A]
    g=13-cost
    groups=sets(g)
    rows=inequalities(g)
    bad={f:L for f,L in rows.items() if f[0]*(den//8)+sum(x*y for x,y in zip(f[1:],m))<0}
    assert den%8==0
    assert all(any(v>>j&1 for v in bad.values())for j in range(len(groups)))
    print('cost',cost,'denominator',den,'infima',m,'violations',len(bad))
    for f,L in sorted(bad.items()):
        lhs=tuple(groups[i] for i in range(len(groups)) if L>>i&1)
        gap=-f[0]*(den//8)-sum(x*y for x,y in zip(f[1:],m))
        print('  ',lhs,fmt(f),'shortfall at numerator scale',gap)
    def works(k):
        n=tuple(Q(8,den)*x for x in k)
        data=[dict(zip(I,n[:4])),dict(zip(E,n[8:])),dict(zip(I,n[4:8]))]
        for G in groups:
            ks,_,rs=system(*data,G)
            x,proof=feasible(len(ks),rs)
            if x is not None:
                verify(len(ks),rs,x,proof)
                return name(G)
        return ''
    assert not works(m)
    hits={}
    for d,vals in enumerate(A):
        j=vals.index(m[d])
        diff=sorted(vals)[1]-m[d]
        if j in hits or not diff:continue
        lift=m.copy()
        lift[d]+=diff/3
        G=works(lift)
        if G:hits[j]=(labels[d],G,str(diff))
    assert set(hits)==set(range(len(P))),(hits,cost)
    print('PASS one marked direction per vertex',cost,[hits[j]for j in range(len(P))])
if __name__=='__main__':
    for c,key,d in ((9,'seven',800),(10,'optimal10',96),(11,'strict11',368),(12,'large',800)):
        test(c,F[key](),d)
