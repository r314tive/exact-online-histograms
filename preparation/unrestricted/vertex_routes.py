"""Finite facts for a prescribed first vertex and arbitrary second parameter."""
from pathlib import Path
from collections import Counter
from itertools import combinations as choose, product
from fractions import Fraction as Q
import runpy,json
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'vary191.py'))
g=env['g']
I=env['I']
M,Qb,R=(g[k] for k in ('M','B','R'))
P,SK,U,E,H,A,X,s=(env['env'][k] for k in ('P','SK','U','E','H','A','B','s'))
rank=env['env']['rank']
edges=set().union(*(set(E[i].values()) for i in I))
targets=set.union(*H.values())

def proof(stable):
    doc=json.loads((here/'robust-routes.json').read_bytes())
    assert len(doc)==len(targets)==14 and {(c,v) for c,v,_ in doc}==targets
    for c,v,rows in doc:
        assert len(rows)==7
        seen=set()
        for row in rows:
            combo=Counter()
            for a,b,y in row:
                assert (a,b) not in seen and Q(y)
                seen.add((a,b))
                for k,x in stable[a,b].items(): combo[k]+=Q(y)*x
            assert {k:x for k,x in combo.items() if x}=={(c,v):1}
    print('PASS 14 unit rows, seven pairwise disjoint witnesses per row')
    for i in I:
        for j in E[i]:
            assert any(s[i] in rr and E[i][j] not in rr for rr in stable.values())
    print('PASS each S-anchor occurs without each one of the three prepared edges')

def check():
    stable=None
    for h in I:
        by={b:env['inspect'](h,b) for b in I}
        base=by[1]
        ordinary = ([(75,i) for i in I] + [(132+2*i,SK) for i in I]
                    + [(22,4),(75,SK)] + [(M(i)[0],i) for i in I])
        assert all(not edges.intersection(by[b][a]) for a in ordinary for b in I)
        print('PASS 14 off-diagonal branches without any prepared edge',h)
        pure={k:z for k,z in base.items() if env['env']['pure'](z) and k not in X.values()}
        assert len(pure)==922
        if stable is None:stable=pure
        for b in I:
            assert all(by[b][k]==r for k,r in stable.items())
            assert {k for k in base if base[k]!=by[b][k]}<=set(X.values())|{g[x](i) for x in 'MNP' for i in I}
        for i in I:
            assert base[R(i)][0,U[i]]==Q(2,69)*int(i==1)
            assert all(by[b][R(i)]==base[R(i)] and by[b][Qb(i)]==base[Qb(i)] for b in I)
            for ab in (Qb(i),R(i)):
                for t in I:
                    assert not set(E[t].values())<=base[ab].keys()
            assert all(E[i][j] not in base[Qb(i)] for j in E[i])
            assert (SK,'01234') not in base[R(i)]
            diff=[]
            for b in I:
                assert {k for k in by[b][M(i)]if k[0]<0}<=H[i]
                dx=Counter(by[b][X[i]])
                dx.subtract(base[X[i]])
                dm=Counter(by[b][M(i)])
                dm.subtract(base[M(i)])
                supp={k for k,x in dx.items() if x}
                assert supp<=set(E[i].values())
                assert all(41*dm[k]+46*dx[k]==0 for k in dx.keys()|dm.keys())
                diff.append(dx)
            assert rank(diff)==2
            assert all(any(row[t] for row in diff) for t in E[i].values())
        print('PASS fixed p vertex',h,'four opposite edge variations, four Q and R supports, rho=e1')
    proof(stable)
    for h in I:
        graph={i:set(I)-{i} if i==h else {h} for i in I}
        patterns=[]
        for flags in product((0,1),repeat=4):
            deferred={i for i in I if flags[i-1]}
            if 1 in deferred:continue
            needs={i:len(graph[i]&deferred)+int(bool(graph[i]-deferred)) for i in I}
            if 16+4-len(deferred)+sum(needs.values())-4==19:
                if h==1:
                    assert deferred=={2,3,4} and needs[h]==3
                else:
                    assert h in deferred and all(needs[j]==1 for j in graph[h])
                patterns.append(sorted(deferred))
        assert patterns
        print('PASS star',h,'exact equality patterns',patterns)
if __name__=='__main__':check()
