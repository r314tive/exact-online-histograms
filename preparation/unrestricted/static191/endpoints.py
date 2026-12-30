"""Static 190-label sections over a vertex and an edge midpoint of p.
All arithmetic exact. The h=2 vertex keeps every branch of static191.
The path uses m0-aff.json. --write for first emission."""
from pathlib import Path
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'generate.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_') and k!='here'})
factor190=runpy.run_path(str(here.parent/'critique30/endpoints.py'))['build']
def generate():
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,peak,obj,offset,cost=bare['formulate'](doc)
 for kind,filename,star in [('staticStar190','f0r-aff',True),('staticPath190','m0-aff',False)]:
  inp=(here/(filename+'.json')).read_bytes()
  print(sha256(inp).hexdigest(),filename)
  sol={tuple(map(int,t)):{int(k):Q(x) for k,x in a.items()} for t,a in json.loads(inp,object_pairs_hook=nodup).items()}
  base=Counter(sol[1,1])
  if star:base.update(sol[2,1])
  vertex={}
  for j in I:
   value=base.copy()
   if j!=1:value.update(sol[1,j])
   assert all(0<=k<len(lp.var) and a>=0 for k,a in value.items())
   dot=lambda t:sum(x*value.get(k,0) for k,x in t.items())
   assert all(a<=dot(t)<=b for t,(a,b) in zip(lp.rows,lp.bounds,strict=True))
   assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
   vertex[j]=factor190(oldrows(value,lp),not star)
   print('PASS 59,939 exact constraints and factorization',kind,j,flush=True)
  doc['layers'][2]=[{'read':[{} for c in A],'skip':{}} for _ in range(190)]
  for h in doc['layers'][1]:
   h['next_skip']={}
   h['next_read']=[{} for c in A]
  axes=[]
  for k in sorted(set().union(*vertex.values())):
   vals=[vertex[j].get(k,Q()) for j in I]
   center=sum(vals)/4
   q=[v-center for v in vals]
   assert center>0 and sum(q)==0
   mode,i,c,t=k
   layer=doc['layers'][mode+1][i]
   root='' if mode else 'next_'
   target=layer[root+'skip'] if c==-1 else layer[root+'read'][c]
   target[str(t)]=str(center)
   if any(q):axes.append([*k,*(['0']*4),*map(str,q)])
  print('axes',len(axes),'moving branches',sorted({(s,b) for k,s,b,t,*_ in axes if not k}))
  print('moving labels',sorted({s for k,s,b,t,*_ in axes if k}))
  assert all(k==1 for k,s,b,t,*_ in axes)
  assert len({s for k,s,b,t,*_ in axes})==8
  dump(kind+'.json',doc);dump(kind+'-axes.json',axes)
if __name__=='__main__':generate()
