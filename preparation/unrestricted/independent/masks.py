"""Cross-check the actual mask constructor at all 16 vertices for affine191."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import runpy
if not __debug__: raise SystemExit('enable assertions')
root=Path(__file__).resolve().parents[1]
env=runpy.run_path(str(root/'family.py'))
s,r=env['s'],env['r']
doc,axes=env['family']('affine191')
alphabet=tuple(range(5))
S=(21,27,34,45)
def equal_laws(old,new,wt):
 for c in (-1,*alphabet):
  def row(z):return z['skip'] if c==-1 else z['read'][c]
  mix=Counter()
  for i,t in wt.items():
   for y,x in row(old[int(i)]).items():mix[y]+=Q(t)*Q(x)
  assert dict(mix)=={y:Q(8,23)*Q(x) for y,x in row(new).items()}
for i in range(1,5):
 for j in range(1,5):
  d=s['lift'](doc,axes,s['unit'](i),s['unit'](j))
  first,middle,last=d['layers']
  clones=r['stages'](d)
  assert set(clones)==set(S)
  for state,(new,mass) in clones.items():
   assert Q(mass)==Q(8,23)
   equal_laws(last,new,middle[state]['next_skip'])
  for mask in range(16):
   output=r['realize'](d,mask,clones)
   first1,middle1,last1=output['layers']
   changes={z for z in range(len(middle)) if middle[z]!=middle1[z]}
   assert changes=={v for k,v in enumerate(S) if mask&(1<<k)}
   assert first1==first and last1[:191]==last and len(last1)==191+len(changes)
   for state in changes:
    assert dict(middle1[state],next_skip=middle[state]['next_skip'])==middle[state]
    ((t,w),)=middle1[state]['next_skip'].items()
    assert int(t)>=191 and (last1[int(t)],w)==clones[state]
   ids={int(i0) for z in middle1 for r0 in [z['next_skip'],*z['next_read']] for i0,x in r0.items() if Q(x)>0}
   assert ids==set(range(len(last1)))
  print('PASS affine191 vertex',i,j,'masks 0..15')
print('PASS 256 actual mask outputs, conditional equality, pure clones, reachability, layer prefix')
