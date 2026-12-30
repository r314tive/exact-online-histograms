"""The sharp families with p=e_2 and p=(e_1+e_2)/2. The q simplex remains free."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('make191.py'))).items() if not k.startswith('_')})
path=runpy.run_path(str(here/'pathspec.py'))
def build(rows,tree):
 active={2,3} if tree else {2}
 white=set(I)-active
 L={('skip',y):bundle(y) for y in Y if y!=A}
 L.update({('prep',w):{(-2,w):Q(1)} for w in X if len(set(w))>=3})
 L['S']={(-1,A):Q(1)}
 L.update(mats())
 graph=path['graph'] if tree else {i:({1,3,4} if i==2 else {2}) for i in I}
 def shared(j,i):
  if not tree:return {(a,w):x for (a,w),x in rows[M(j)].items() if a>=0}
  return {(c,(path['edge'](i,j) if path['toward'](i,c)==j else U[j])):m for c in A}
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
def emit_family(tree):
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,peak,obj,offset,cost=bare['formulate'](doc)
 inp=(here/('path-aff.json' if tree else 'joint-aff.json')).read_bytes()
 print(sha256(inp).hexdigest(),'tree' if tree else 'star')
 solution={tuple(map(int,t)):{int(k):Q(x) for k,x in a.items()} for t,a in json.loads(inp,object_pairs_hook=nodup).items()}
 vertex={}
 for j in I:
  value=Counter(solution[1,1])
  if not tree:value.update(solution[2,1])
  if j!=1:value.update(solution[1,j])
  assert all(0<=k<len(lp.var) and a>=0 for k,a in value.items())
  dot=lambda t:sum(x*value.get(k,0) for k,x in t.items())
  assert all(a<=dot(t)<=b for t,(a,b) in zip(lp.rows,lp.bounds,strict=True))
  assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
  vertex[j]=build(oldrows(value,lp),tree)
  print('PASS 59,939 exact constraints and factorization',j,flush=True)
 doc['layers'][2]=[{'read':[{} for c in A],'skip':{}} for _ in range(190)]
 for h in doc['layers'][1]:
  h['next_skip']={}
  h['next_read']=[{} for c in A]
 keys=sorted(set().union(*vertex.values()))
 axes=[]
 for k in keys:
  vals=[vertex[j].get(k,Q()) for j in I]
  center=sum(vals)/4
  q=[v-center for v in vals]
  assert center>0 and sum(q)==0
  kind,i,c,t=k
  layer=doc['layers'][kind+1][i]
  root='' if kind else 'next_'
  target=layer[root+'skip'] if c==-1 else layer[root+'read'][c]
  target[str(t)]=str(center)
  if any(q):axes.append([*k,*(['0']*4),*map(str,q)])
 print('axes',len(axes),'moving branches',sorted({(s,b) for k,s,b,t,*_ in axes if not k}))
 print('moving labels',sorted({s for k,s,b,t,*_ in axes if k}))
 assert {t for k,s,b,t,*_ in axes if not k}.isdisjoint({s for k,s,b,t,*_ in axes if k})
 tag='path190' if tree else 'star190'
 write(tag+'.json',doc);write(tag+'-axes.json',axes)
if __name__=='__main__':
 for tree in (True,False):emit_family(tree)
