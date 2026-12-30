"""Small projections and cyclic stabilizers, no inclusion-check modules imported."""
if not __debug__: raise SystemExit('enable assertions')
from itertools import combinations
from pathlib import Path
import runpy,json
I=runpy.run_path(str(Path(__file__).with_name('independent13.py')))
S,rot,mode=map(I.get,('S','rot','mode'))
def projections(nodes):
    return [tuple(rot(p,j) for p in nodes) for j in range(3)]
def nocoll(nodes):
    return len(set(p[1:]for p in nodes))==8
special=[nodes for nodes in combinations(S,8) if any(map(nocoll,projections(nodes)))]
leftover=[nodes for nodes in special if all(mode(p)!=1 for p in projections(nodes))]
print('8-point subsets projecting to 8 cells in >=1 orientation',len(special),'not handled by first criterion',len(leftover))
assert not leftover
table=json.loads(Path(__file__).with_name('witnesses.json').read_text())
orbits=[]
for m in map(int,table):
    nodes=[p for j,p in enumerate(S) if m&(1<<j)]
    orbit={sum(1<<S.index(q)for q in group) for group in projections(nodes)}
    assert m==min(orbit)
    orbits.append(orbit)
assert len(set.union(*orbits))==sum(map(len,orbits))==264
assert all(65535^(1<<j) in set.union(*orbits) for j in range(16))
print('Distinct cyclic orbits of size 3 among the 264 exceptions:',sum(len(o)==3 for o in orbits))
print('Distinct singleton orbits among 264 exceptions:',sum(len(o)==1 for o in orbits))
