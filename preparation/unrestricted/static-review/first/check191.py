"""Read only separated191 and its axes via the standard position counter."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,runpy,json
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parents[1]/'static191/verify.py'))
def load(tag):
    data=(here/(tag.replace('static191','separated191')+'.json')).read_bytes()
    print(tag.replace('static191','separated191'),hashlib.sha256(data).hexdigest())
    return json.loads(data,object_pairs_hook=env['unique'])
axes=load('separated191-axes')
assert len(axes)==290
p={s for kind,s,c,t,*a in axes if any(map(Q,a[:4]))}
q={s for kind,s,c,t,*a in axes if any(map(Q,a[4:]))}
assert len(p)==12 and len(q)==8 and not (p&q)
assert all(kind==1 for kind,*a in axes)
print('p-only',sorted(p),'q-only',sorted(q))
env['inspect'].__globals__['load']=load
env['inspect']()
print('PASS independent position checks on separated191')
