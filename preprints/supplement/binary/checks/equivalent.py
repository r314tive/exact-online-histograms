"""A change in a policy table need not change its word laws or its read profile."""
from fractions import Fraction as Q
import json
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit('Run with assertions enabled')
main=runpy.run_path(str(Path(__file__).with_name('check.py')))
witness=main['SOURCE']/'opt-11.json'
doc=json.loads(witness.read_bytes())
before=main['replay'](doc,'AB')
table={(h,g):Q(s) for h,g,s in doc['entries']}
new=table.copy()
# The face AA*B* is the disjoint union of AAAB* and AABB* as sets of
# compatible true words. Move the same amount in opposite directions.
eps=Q(399639593,1092393767640)
for h,u,v in [('AA*B*','AB','AA'), ('AAAB*','AA','AB'), ('AABB*','AA','AB')]:
    assert new[h,u]>=eps
    new[h,u]-=eps
    new[h,v]=new.get((h,v),0)+eps
doc['entries']=[[h,g,str(v)] for (h,g),v in new.items() if v]
assert table!=new and len(doc['entries'])==len(table)==3132
assert before==main['replay'](doc,'AB')
print('PASS alternative conditional answers with the same word laws and read probabilities')
