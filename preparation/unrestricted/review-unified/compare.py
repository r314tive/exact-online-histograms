"""Independent finite tests for endpoint.tex 2026-12-30. Run python3 -IBS with assertions enabled."""
import itertools as it
import hashlib, platform, os, sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
assert __debug__
V=(0,1,2,3)
r,t=0,1
E=tuple(it.combinations(V,2))
DIR=tuple(it.permutations(V,2))
ALL=frozenset(V)
J=ALL-{r}
U=Path(__file__).resolve().parents[1]
def metadata():
 print(platform.platform(), platform.machine(), platform.python_version(), 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
 for name in ('shorter-q/endpoint.tex','shorter-q/rank.tex','shorter-q/sensitivity.tex','shorter-q/refined.py','read-root8/premises.py'):
  print(name,hashlib.sha256((U/name).read_bytes()).hexdigest())

def subsets(items,cap):
 return tuple(frozenset(y) for d in range(min(len(items),cap)+1) for y in it.combinations(items,d))

def options(z):
 for bag in it.combinations_with_replacement(subsets(V,2),z):
  users=[frozenset(j for j,w in enumerate(bag) if i in w) for i in V]
  must=frozenset((i,b) for i,b in DIR if users[i] <= users[b])
  yield bag,users,must
def diagrams(sec10,z):
 """Before marks. Zero components can be discarded early where a forced arrow is impossible."""
 for na in range(7-z):
  for axes in it.combinations(E,na):
   neighbours=[ALL-{s}-set().union(*(set(e) for e in axes if s in e)) for s in V]
   faces=tuple((s,i,b) for s,i,b in it.permutations(V,3) if i in neighbours[s] and b in neighbours[s]&neighbours[i])
   transverse=[tuple((i,b) for i,b in E if s not in (i,b) and i in neighbours[b]) for s in V]
   room=6-z-na
   for ranks in it.product(range(room+1),repeat=4):
    if sum(ranks)>room:continue
    dang={i for i in J if not ranks[i] and neighbours[i]}
    if not sec10 and (dang or na+sum(ranks)<2+max(ranks)):continue
    invalid=any(len(neighbours[i])>1 or dang-{i}-neighbours[i] for i in dang)
    lines={i for i in V if ranks[i]==1}
    yield axes,ranks,invalid,neighbours,faces,transverse,lines

def data(kind,flags):
 sec10=kind!='second'
 heavy=kind=='heavy'
 extra=(heavy or not sec10) and 'noextra' not in flags
 regular={2,3} if heavy else (set() if sec10 else {1,2,3})
 if 'noreg' in flags:regular.clear()
 witness=[]
 count=[]
 for z in range(5):
  options_z=list(options(z))
  total=0
  leftovers=[]
  for axes,h,invalid,nbr,faces,transverse,lines in diagrams(sec10,z):
   if len(axes)+sum(h)<2+max(h):continue
   total+=len(options_z)
   dangling={i for i in J if not h[i] and nbr[i]}
   if 'novol' not in flags:
    if 'nomultiple' not in flags and any(len(nbr[i])>1 for i in dangling):continue
    if 'nopaired' not in flags and any(dangling-{i}-nbr[i] for i in dangling):continue
   if 'nosingle' not in flags and any(h[i]==0 and nbr[i] for i in regular):continue
   core={(s,i) for s,i in DIR if i in nbr[s] or (sec10 and i==r)}
   for bag,users,must in options_z:
    if any((s,i) in core and not h[i] for s,i in must):continue
    ban={(i,b) for s,i,b in faces if not users[s] and {i,b}<=lines and (b,i) in must}
    if must&ban:continue
    if not sec10 and 'nobase' not in flags and not h[r] and any(b==r and i in lines and len(users[s])==1 and users[s]<=users[i] for s,i,b in faces):continue
    specials={(s,i) for s,i,k in faces if extra and k in lines&regular and len(users[s])==1 and users[s]<=users[k]}
    if 'onlyroot' in flags:specials={e for e in specials if e[1]==r}
    if 'onlymarked' in flags:specials={e for e in specials if h[e[1]]!=0}
    zero=(not h[r] and 'noabs' not in flags) or (h[r]==1 and (t,r) in must and 'nopin' not in flags)
    for K in it.product(*(subsets(ALL-{i},h[i]) for i in V)):
     arrows=set(must)
     positives=set()
     tested=set()
     for s in V:
      exhausted={i for i in ALL-{s} if h[i]==len(K[i]-{s})}
      if any((s,i) in specials for i in exhausted):break
      keep={i for i in ALL-{s} if (s,i) not in ban and (i not in exhausted or (s,i) not in core)}
      if any((s,i) in must for i in ALL-{s}-keep):break
      valid={i for i in ALL-{s} if s not in K[i]}
      if not sec10 and s==t and not {2,3}<=nbr[r]:valid.discard(r)
      edges={(i,b) for i,b in transverse[s] if {i,b}<=valid}
      certain=set(edges)
      if heavy and not zero:certain.discard((0,1))
      if not sec10 and 'notestt' in flags and s==t:certain={e for e in certain if 0 not in e}
      tested.update((s,min(i,b),max(i,b)) for i,b in certain)
      if len(keep)<1+int(bool(certain)):break
      if (certain or 'unconditional' in flags) and len(keep)==2:
       arrows.update((s,i) for i in keep)
       if len(edges)==3:
        for i in keep&lines&nbr[s]:
         if not sec10 and s==t and (i==r or 'nopost' in flags):continue
         if heavy and i==1 and (('noheavypos' in flags) or s!=r and (h[r] or 'noposabs' in flags)):continue
         if 'nopos' not in flags:positives.add(i)
     else:
      if any((i,b) in arrows and (b,i) in arrows and (
         ('norecheck' not in flags and {i,b}<=lines and not users[s]) or
         ('notri1' not in flags and {i,b}<=positives and (s,min(i,b),max(i,b)) in tested and users[s]<=users[i]|users[b])
         ) for s,i,b in faces):continue
      if 'notri2' not in flags and any({s,i,b}<=positives and len(users[i])==1 and users[i]==users[b] for s,i,b in faces):continue
      leftovers.append((axes,h,tuple(tuple(sorted(x)) for x in bag),tuple(tuple(sorted(x)) for x in K)))
  expected=(2767,14157,32670,38610,15015) if sec10 else (245,693,726,286,0)
  assert total==expected[z]
  count.append(len(leftovers))
  witness.extend(leftovers)
 return count,witness
import runpy
if __name__=='__main__':
 metadata()
 reference=runpy.run_path(str(U/'shorter-q/refined.py'))['run']
 modes={
  'first':('ordinary',{'no_degree':'nomultiple','no_pair':'nopaired'}),
  'heavy':('exceptional',{'no_triangle':'noextra','no_absent':'noabs','no_pin':'nopin','no_positive':'noheavypos'}),
  'second':('combined',{'no_transfer':'notestt','no_recheck':'norecheck'})
 }
 for name,(mode,controls) in modes.items():
  default={'nopos','nobase'} if name=='second' else set()
  for control,flag in [(None,None)]+list(controls.items()):
   counts,ours=data(name,default|({flag} if flag else set()))
   theirs=reference(mode,control)
   assert set(ours)==theirs and len(ours)==len(theirs)
   print('IDENTICAL', mode, control, len(ours),'surviving labelled patterns')
  if name=='second':
   for alt in ('unconditional','noextra','novol'):
    cnt,rows=data(name,default|{alt})
    print('TEXT DIAGNOSTIC',alt,cnt)
 print('PASS 3 base modes and 8 altered modes. Full sets checked.')
