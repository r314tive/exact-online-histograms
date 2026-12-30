"""Reproduce the exact same 191-label family at all vertices from the branch certificate.
Only standard library and local exact scripts. --write for first emission."""
from pathlib import Path
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parent/'critique30/make191.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_') and k!='here'})
def dump(name,obj):
 out=here/name
 data=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
 if sys.argv[1:]==['--write']:
  with out.open('xb') as f:f.write(data)
 assert out.read_bytes()==data
 print(sha256(data).hexdigest(),name)
def static_labels(rows):
 # The three R_ij at fixed i have equal F. In addition, give the R_i label
 # the common minimum of the three P masses on each pair of edges.
 L=labels191(rows)
 for i in I:
  for j in I:
   if j==i:continue
   v=(0,0,*sorted(set(I)-{i,j}))
   p=min(rows[K[i],b].get((-2,v),0) for b in I if b!=i)
   if p:L[R(i)][-2,v]=p
 return L
def static_factor(rows):
 L=static_labels(rows)
 ids={j:k for k,j in enumerate(L)}
 Z={}
 for (s,b),r0 in sorted(rows.items()):
  for key,x in factor((s,b),r0,L).items():Z[0,s,b,ids[key]]=Q(x*size(L[key]),56)
 for k,q in enumerate(L.values()):
  out=terminal(q)
  for c,v in enumerate([out['skip'],*out['read']],-1):
   for j,x in v.items():Z[1,k,c,int(j)]=Q(x)
 return Z
def reconstruct():
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,peak,obj,offset,cost=bare['formulate'](doc)
 inp=(here/'f0r-aff.json').read_bytes()
 print(sha256(inp).hexdigest(),'f0r-aff.json')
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
  branches=oldrows(value,lp)
  # Expose the common prepared coordinates directly. Residual P at each
  # of the three read branches is independent of p and q.
  signature={}
  for k in I:
   signature[k,'skip']=branches[K[k],-1]
   common=Counter()
   for l in I:
    if k==l:continue
    v=(0,0,*sorted(set(I)-{k,l}))
    weights={b:branches[K[k],b][-2,v] for b in I if b!=k}
    common[v]=min(weights.values())
    signature[k,v]={b:z-common[v] for b,z in weights.items()}
   signature[k,'mass']=sum(common.values())
  if i==j==1:
   fixed=signature
   print('P mass bundled on R_i before normalization',*[str(fixed[k,'mass']) for k in I])
  assert fixed==signature
  vertex[i,j]=static_factor(branches)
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
 assert not any(k==0 for k,s,b,t,*_ in axes)
 assert {s for k,s,b,t,*z in axes if any(map(Q,z[4:]))}=={172,173,177,178,182,183,187,188}
 dump('static191.json',doc);dump('static191-axes.json',axes)
if __name__=='__main__':reconstruct()
