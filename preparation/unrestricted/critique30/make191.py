"""Reconstruct the affine 191 family from seven exact LP solutions.
Only discovery used optimization. This client runs with the standard library."""
from pathlib import Path
from fractions import Fraction as Q
import sys,runpy,json
from itertools import product
from collections import Counter,defaultdict
from hashlib import sha256
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'replay.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_')})
def oldrows(val,lp):
 R=defaultdict(Counter)
 for k,x in val.items():
  if x==0:continue
  t=lp.var[k]
  if len(t)!=4:continue
  s,b,c,v=t
  if c>=0:
   p=list(Y[v]);p.remove(c);w=tuple(p)
  else:w=Y[v] if c==-1 else v
  R[s,b][c,w]=x
 assert len(R)==1049
 return R
def labels191(rows):
 L={('skip',y):bundle(y) for y in Y if y!=A}
 L.update({('prep',w):{(-2,w):Q(1)} for w in X if len(set(w))>=3})
 L['S']={(-1,A):Q(1)}
 L.update(mats())
 for i in I:
  for a in (M(i),N(i),P(i),B(i)):L[a]=dict(rows[a])
  L[R(i)]={(c,w):x for (c,w),x in rows[R(i)].items() if c>=0}
 assert len(L)==191 and sum(not pure(z) for z in L.values())==31
 return L
def raw(rowset):
 L=labels191(rowset)
 ids={j:k for k,j in enumerate(L)}
 Z={}
 for (s,b),r0 in sorted(rowset.items()):
  for key,x in factor((s,b),r0,L).items():Z[0,s,b,ids[key]]=Q(x*size(L[key]),56)
 for k,q in enumerate(L.values()):
  out=terminal(q)
  for c,v in enumerate([out['skip'],*out['read']],-1):
   for j,x in v.items():Z[1,k,c,int(j)]=Q(x)
 return Z
def write(name,obj):
 dst=here/name
 data=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
 if sys.argv[1:]==['--write']:
  with dst.open('xb') as f:f.write(data)
 else:assert not sys.argv[1:]
 assert dst.read_bytes()==data
 print(sha256(data).hexdigest(),name)
def generate():
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,peak,obj,offset,cost=bare['formulate'](doc)
 inp=(here/'joint-aff.json').read_bytes()
 print(sha256(inp).hexdigest(),'joint-aff.json')
 solution={tuple(map(int,t)):{int(k):Q(x) for k,x in a.items()} for t,a in json.loads(inp,object_pairs_hook=nodup).items()}
 assert set(solution)=={(1,j) for j in I}|{(j,1) for j in I}
 base=solution[1,1]
 vertex={}
 for i,j in product(I,repeat=2):
  value=Counter(base)
  if i!=1:value.update(solution[i,1])
  if j!=1:value.update(solution[1,j])
  assert all(0<=k<len(lp.var) and a>=0 for k,a in value.items())
  dot=lambda t:sum(x*value.get(k,0) for k,x in t.items())
  assert all(a<=dot(t)<=b for t,(a,b) in zip(lp.rows,lp.bounds,strict=True))
  assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
  vertex[i,j]=raw(oldrows(value,lp))
  print('PASS 59,939 exact constraints and factorization',i,j,flush=True)
 doc['layers'][2]=[{'read':[{} for c in A],'skip':{}} for _ in range(191)]
 for h in doc['layers'][1]:
  h['next_skip']={}
  h['next_read']=[{} for c in A]
 keys=sorted(set().union(*vertex.values()))
 axes=[]
 for k in keys:
  vals={v:z.get(k,Q()) for v,z in vertex.items()}
  center=sum(vals.values())/16
  p=[sum(vals[i,j] for j in I)/4-center for i in I]
  q=[sum(vals[i,j] for i in I)/4-center for j in I]
  assert center>0 and sum(p)==sum(q)==0
  assert all(vals[i,j]==center+p[i-1]+q[j-1] for i,j in vals)
  kind,i,c,t=k
  layer=doc['layers'][kind+1][i]
  root='' if kind else 'next_'
  target=layer[root+'skip'] if c==-1 else layer[root+'read'][c]
  target[str(t)]=str(center)
  if any(p+q):axes.append([*k,*map(str,p+q)])
 print('axes',len(axes),'moving branches',sorted({(s,b) for k,s,b,t,*_ in axes if not k}))
 print('moving labels',sorted({s for k,s,b,t,*_ in axes if k}))
 assert {t for k,s,b,t,*_ in axes if not k}.isdisjoint({s for k,s,b,t,*_ in axes if k})
 write('affine191.json',doc);write('affine191-axes.json',axes)
if __name__=='__main__':generate()
