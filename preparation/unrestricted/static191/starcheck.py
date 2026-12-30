"""For the static191 branch array, recompress each p vertex, keeping the whole q simplex."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).parent.parent/'critique30/make191.py')).items() if not k.startswith('_')})
path=runpy.run_path(str(here/'pathspec.py'))
def build(rows,h):
 active={2,3,4} if h==1 else {h}
 white=set(I)-active
 L={('skip',y):bundle(y) for y in Y if y!=A}
 L.update({('prep',w):{(-2,w):Q(1)} for w in X if len(set(w))>=3})
 L['S']={(-1,A):Q(1)}
 L.update(mats())
 graph={i:(set(I)-{h} if i==h else {h}) for i in I}
 def shared(j,i):
  if h!=1:return {(a,w):x for (a,w),x in rows[M(j)].items() if a>=0}
  return {(c,(path['edge'](i,j) if c!=i else U[j])):m for c in A}
 def free(ab):return {(a,w):x for (a,w),x in rows[ab].items() if a>=0}
 for i in I:
  L[N(i)]=dict(rows[N(i)]);L[P(i)]=dict(rows[P(i)])
  L[R(i)]=free(R(i));assert size(L[R(i)])==r
  if i in active:L[M(i)]=dict(rows[M(i)])
  else:
   L[B(i)]=dict(rows[B(i)])
   for j in sorted(graph[i]):
    L['share',i,j]=shared(i,j)
    assert size(L['share',i,j])==m
 assert len(L)==190 and sum(not pure(t) for t in L.values())==30
 def fact(ab,row):
  q=Counter();res=Counter(row)
  def take(key,x=1):
   q[key]+=x
   for w,y in L[key].items():res[w]-=x*y
  if ab in {M(j) for j in white}:
   j=next(j for j in white if M(j)==ab)
   for i in graph[j]:take(('share',j,i))
  elif ab in {B(i) for i in active}:
   i=next(i for i in active if B(i)==ab)
   take(R(i),Q(3,4))
   for j in graph[i]:take(('share',j,i),r/(4*m))
  else:return factor(ab,row,L)
  assert min(res.values())>=0
  q.update(factor((-50,-50),+res,L))
  return q
 Z={}
 ids={j:k for k,j in enumerate(L)}
 for (s,b),r0 in sorted(rows.items()):
  for key,x in fact((s,b),r0).items():Z[0,s,b,ids[key]]=Q(x*size(L[key]),56)
 for k,q in enumerate(L.values()):
  out=terminal(q)
  for c,v in enumerate([out['skip'],*out['read']],-1):
   for j,x in v.items():Z[1,k,c,int(j)]=Q(x)
 return Z
def verify():
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,*_=bare['formulate'](doc)
 inp=(here.parent/'static191/f0r-aff.json').read_bytes()
 solution={tuple(map(int,t)):{int(k):Q(x) for k,x in a.items()} for t,a in json.loads(inp,object_pairs_hook=nodup).items()}
 E=runpy.run_path(str(here/'verify.py'))
 reference=None
 for h in I:
  compressed={}
  for j in I:
   x=Counter(solution[1,1])
   if h!=1:x.update(solution[h,1])
   if j!=1:x.update(solution[1,j])
   z=oldrows(x,lp)
   for i in I:
    for l in I:
     if i!=l:assert z[M(i)][i,path['edge'](i,l)]==m*int(h in (i,l))
   compressed[j]=build(z,h)
   common=[(ab,q) for ab,q in sorted(z.items()) if pure(q) and ab not in {(K[i],-1) for i in I}]
   if reference is None:reference=common
   assert common==reference
   assert len(common)==922 and E['rank']([q for ab,q in common])==160
   assert not any(all(q[c,v] for c in A) for q in z.values() for v in X)
  support=set().union(*compressed.values())
  changing={k for k in support if len({r.get(k,0) for r in compressed.values()})>1}
  changing_rows={(s,b) for mode,s,b,t in changing if not mode}
  assert not changing_rows
  for s in range(190):
   for old in X:
    fit=set(A)
    for t0 in compressed.values():
     vals=[t0.get((1,s,c0,Y.index(tuple(sorted((*old,c0))))),0) for c0 in A]
     fit.intersection_update(k for k in A if vals[k]==min(vals))
    assert fit
  print('PASS static routing and common minimizers at vertex',h)
  moving={s for mode,s,b,t in changing if mode}
  assert not moving & {t for mode,s,b,t in changing if not mode}
  print('PASS p=e'+str(h)+', four q vertices; full branch reproduction through 190 labels; rank 160 on 922 constant pure rows')
if __name__=='__main__':verify()
