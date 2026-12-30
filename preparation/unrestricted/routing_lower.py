"""Exact checks for transition rows of the family affine191."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import runpy
if not __debug__:
    raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parent/'paper-review'/'family-price.py'))
for name in 'C I SK P B A U s E H rank split decode pure mix'.split():
    globals()[name]=env[name]
fam=runpy.run_path(str(here/'family.py'))
section=fam['s']
def inspect():
    doc,axes=fam['family']('affine191')
    assert {(i,c) for mode,i,c,j in axes if not mode}==set(B.values())
    stable=None
    edge_laws={}
    all_coefs={}
    support={}
    for a,b in product(I,repeat=2):
        table=section['lift'](doc,axes,section['unit'](a),section['unit'](b))
        top,middle,final=table['layers']
        assert len(final)==191
        laws=[split(decode(row,'',126)) for row in final]
        routes={}
        for i,row in enumerate(middle):
            paths=decode(row,'next_',191)
            for c in (SK,*C):
                wt={t:x for (d,t),x in paths.items() if d==c}
                if wt:routes[i,c]=wt
        rows={ab:mix(wt,laws) for ab,wt in routes.items()}
        assert len(rows)==1049
        for ab,rr in rows.items(): support.setdefault(ab,set()).update(rr)
        clean={ab:rr for ab,rr in rows.items() if pure(rr)}
        assert len(clean)==926
        for i in I:
            r=clean.pop(B[i])
            assert set(r)<=H[i]
            assert r[s[i]]==r[P,U[i]]==Q(2,23) and sum(r.values())==Q(8,23)
            anchor=(B[i][0]+1,0)
            assert s[i] in clean[anchor] and clean[anchor].keys()<=H[i]
            for t,e in E[i].items():
                label,=(j for j in routes[B[i]] if laws[j]=={e:Q(1)}) if r[e] else (None,)
                if label is not None:
                    assert routes[B[i]][label]==r[e]
                    all_coefs.setdefault((i,t),set()).add(label)
                edge_laws[a,b,i,t]=r[e]
        if stable is None:stable=clean
        assert stable==clean
    assert len(stable)==922 and rank(stable.values())==160
    good=[rr for rr in stable.values() if not set(s.values()).intersection(rr) and all(len(rr.keys()&H[i])<=1 for i in I)]
    assert len(good)==838 and rank(good)==156
    assert rank(good+[stable[B[i][0]+1,0] for i in I])==160
    print('PASS 922 constant pure rows, 838 restricted rows of rank 156, four private anchors')
    assert not any(s[i] in rr for rr in good for i in I)
    for i,j in combinations(I,2):
        assert H[i]&H[j]=={E[i][j]}
    for ab,supp in support.items():
        for c,w in supp:
            if c==0:assert any((j,w) not in supp for j in I)
    assert len(all_coefs)==12 and all(len(ts)==1 for ts in all_coefs.values())
    assert {(B[i][0],SK,next(iter(ts))) for (i,t),ts in all_coefs.items()} == {(i,c,j) for f,i,c,j in axes if not f}
    print('PASS nonconstant weights are precisely the 12 edge coordinates')
    # Probability units. The shift of an undirected pair is independent of q.
    for i,t in combinations(I,2):
        def pair(a,b):return edge_laws[a,b,i,t]+edge_laws[a,b,t,i]
        for a,b in product(I,repeat=2):
            assert pair(a,b)-pair(4,4)==-Q(2,69)*(int(a in (i,t))-int(4 in (i,t)))
    print('PASS all six opposite sums at 16 vertices')
    dif={}
    for i in I:
        dif[i]=[]
        for t in E[i]:
            a0=edge_laws[4,4,i,t]
            q=tuple([edge_laws[a,4,i,t]-a0 for a in I[:-1]]+[edge_laws[4,b,i,t]-a0 for b in I[:-1]])
            assert all(edge_laws[a,b,i,t]==edge_laws[a,4,i,t]+edge_laws[4,b,i,t]-a0 for a,b in product(I,repeat=2))
            dif[i].append(dict(enumerate(q)))
    for n in range(1,5):
        for sub in combinations(I,n):
            assert rank([r for i in sub for r in dif[i]])==min(2*n,6)
            assert rank([{j:x for j,x in r.items() if j>=3} for i in sub for r in dif[i]])==min(2*n,3)
    print('PASS 15 dimensions of linear maps on groups of rows, any three have trivial joint kernel')
    return edge_laws,dif

if __name__=='__main__': inspect()
