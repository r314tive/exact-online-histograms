"""Independent exact check using only the JSON machines and audit.py's position counter.
No LP code, no branch certificates or optimizer. Python 3.10+ standard library."""
from pathlib import Path
from itertools import product
from math import lcm,comb
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
import runpy,json
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'audit.py'))
A,I,Y,X,U,MULT,law,unique=[env[k] for k in ('A','I','Y','X','U','MULT','law','unique')]
D=env['read']('exact/data/machine179.json')
def load(tag):
 buf=(here/(tag+'.json')).read_bytes()
 print(sha256(buf).hexdigest(),tag)
 return json.loads(buf,object_pairs_hook=unique)
def rows(layer,n):
 out={};tx={}
 for i,r in enumerate(layer):
  assert set(r)==({'read','skip'} if not n else {'read','skip','next_read','next_skip'})
  for prefix,target,lim in [('',out,126)]+([('next_',tx,n)] if n else []):
   assert len(r[prefix+'read'])==5
   for c,d in enumerate([r[prefix+'skip'],*r[prefix+'read']],-1):
    for k,x in d.items():
     j=int(k)
     assert k==str(j) and 0<=j<lim and type(x)==str and Q(x)>0
     target[i,c,j]=Q(x)
 return out,tx
def strip(t):
 q=0
 for v in X:
  a=min(t.get((c,v),0) for c in A)
  if a:q+=a
 return q
def decode(n,raw,tx,sc):
 def old(c,j):
  if c<0:return Y[j]
  w=list(Y[j]);w.remove(c);return tuple(w)
 r=[{} for i in range(n)]
 g={(i,c):{} for i in range(n) for c in (-1,*A)}
 for (i,c,j),x in raw.items():
  if x:
   a=x*sc;assert a.denominator==1 and a>0
   r[i][c,old(c,j)]=a.numerator
 for (i,c,j),x in tx.items():
  if x:
   a=x*sc;assert a.denominator==1 and a>0
   g[i,c][j]=a.numerator
 for i in range(n):
  s=Counter()
  for (c,v),x in r[i].items():s[c]+=x
  for c in A:assert s[c]+s[-1]==sc
  if tx:
   for c in (-1,*A):assert sum(g[i,c].values())==s[c]
 return r,g
def step(mu,g,b):
 ans=Counter()
 for i,w in mu.items():
  for c in (-1,b):
   for j,x in g[i,c].items():ans[j]+=w*x
 return ans
def check(mu,den,t,s,z):
 assert sum(mu.values())==den
 a=Counter()
 for i,x in mu.items():
  for u,v in t[i].items():a[u]+=x*v
 w=tuple(sorted(z))
 d,best=law(w)
 basis=comb(len(z)+1,5)
 prod=den*s
 assert a.keys()==d.keys() and all(a[k]*basis==v*prod for k,v in d.items())
 return Q(best,basis)-Q(sum(x*strip(t[i]) for i,x in mu.items()),prod)
def pref():
 x,m=rows(D['layers'][0],179)
 y,_=rows(D['layers'][1],len(D['layers'][2]))
 sc=lcm(*(x.denominator for x in (*x.values(),*y.values(),*m.values())))
 t,m0=decode(126,x,m,sc)
 t1,_=decode(179,y,{},sc)
 mus=[];seen=set()
 for i,w in enumerate(Y):
  assert check({i:1},1,t,sc,w)==0
  for a in A:
   mu=step({i:1},m0,a);seen.update(mu)
   assert check(mu,sc,t1,sc,(*w,a))==0
   mus.append(((*w,a),mu,MULT[w]))
 assert len(seen)==179 and len(mus)==630
 print('PASS D prefix, both joint laws, both earlier deficits zero')
 return mus,sc,y
def rank(rows):
 basis={}
 for r in sorted(rows,key=len):
  z={k:Q(x) for k,x in r.items() if x}
  while z:
   k=min(z)
   q=z.pop(k)
   if k not in basis:
    basis[k]={c:x/q for c,x in z.items()}
    break
   for c,x in basis[k].items():
    y=z.get(c,0)-q*x
    if y:z[c]=y
    else:z.pop(c,None)
 return len(basis)
def split(t):
 z=Counter(t)
 for v in X:
  a=min(t.get((c,v),0) for c in A)
  if a:
   z[-2,v]=a
   for c in A:z[c,v]-=a
 return +z
def kind(t):
 left={(c,v) for c,v in t if c>=0}
 if not left:return 'S' if (-1,A) in t else 'pure'
 if any(v not in U for c,v in left):return 'special'
 if any(v==U[c] for c,v in left):return 'diag'
 return 'off'
def expected(w,b,p,q):
 if len(set(w))==5:
  i=next(i for i in A if w.count(i)==2)
  if i==0:return Q(68,3) if b==0 else Q(4)
  if b!=i:return Q()
  return Q(32 if w[-1] in (0,i) else 16,3)
 if len(set(w))==4 and w.count(0)>=2:
  i=next(i for i in I if i not in w)
  return Q(w.count(0),3)*(4*p[i-1]+(8+q[i-1] if b==0 else Q(7,2) if b==i else 4))
 return Q()
def unit(i):return tuple(Q(int(j==i)) for j in I)
bar=(Q(1,4),)*4
def inspect(tag,mus,den,stop):
 doc=load(tag)
 h=doc['layers'];n=len(h[2])
 assert doc['k']==5 and h[0]==D['layers'][0] and len(h[1])==179
 assert n==(191 if tag=='affine191' else 190)
 for old,new in zip(D['layers'][1],h[1],strict=True):assert old['skip']==new['skip'] and old['read']==new['read']
 _,tr=rows(h[1],n);last,_=rows(h[2],0)
 axes={} if tag=='machine190' else load(tag+'-axes')
 data={}
 for mode,s,c,t,*a in axes:
  assert mode in (0,1) and len(a)==8 and (mode,s,c,t) not in data
  assert (s,c,t) in (tr,last)[mode]
  v=tuple(map(Q,a))
  assert any(v) and sum(v[:4])==sum(v[4:])==0
  if n==190:assert not any(v[:4])
  data[mode,s,c,t]=v
 mov={s for mode,s,c,t in data if mode}
 dest={t for mode,s,c,t in data if not mode}
 assert mov.isdisjoint(dest)
 minima={(i,v):set(A) for i in mov for v in X}
 # Star and path vary only q. Their profile p is prescribed externally.
 if tag=='machine190':points=[(unit(2),unit(2))]
 elif tag=='affine191':points=[(bar,bar)]+[(unit(i),unit(j)) for i,j in product(I,repeat=2)]
 else:
  p=unit(2) if tag=='star190' else (Q(1,2),Q(1,2),Q(),Q())
  points=[(p,bar)]+[(p,unit(j)) for j in I]
 for j0,(p,q) in enumerate(points):
  a,b=tr.copy(),last.copy()
  for (mode,s,c,t),u in data.items():
   r=(a,b)[mode];r[s,c,t]+=sum(x*y for x,y in zip(p+q,u))
   assert r[s,c,t]>=0
  scale=lcm(*(x.denominator for x in (*a.values(),*stop.values())))
  z=lcm(*(x.denominator for x in b.values()))
  _,T=decode(179,stop,a,scale);raw,_=decode(n,b,{},z)
  for (i,v),ss in minima.items():
   v0=[raw[i].get((c,v),0) for c in A]
   ss.intersection_update(k for k in A if v0[k]==min(v0))
   assert ss
  L=[split(t) for t in raw]
  stats=Counter(map(kind,L))
  assert stats['pure']==160 and stats['S']==1
  pure=[];branches=[];used=set()
  for ab,w in T.items():
   if not w:continue
   R=Counter()
   for i,x in w.items():
    for k,y in L[i].items():R[k]+=x*y
   assert not any(all(R[c,v] for c in A) for v in X)
   if kind(R)=='pure':
    pure.append(R);used.update(w)
   branches.append(R)
  assert len(branches)==1049 and len(pure)==926 and len(used)==160
  best=Q();total=Q();count=0;seen=set()
  # Sum by middle branch before evolving. Precompute terminal preparation.
  prep=[strip(x) for x in raw]
  for w,mu,mult in mus:
   for letter in A:
    mu1=step(mu,T,letter);seen.update(mu1)
    assert sum(mu1.values())==den*scale
    target,oracle=law(tuple(sorted((*w,letter))))
    got=Counter();paid=0
    for i,x in mu1.items():
     paid+=x*prep[i]
     for k,y in raw[i].items():got[k]+=x*y
    f=den*scale*z
    assert target.keys()==got.keys() and all(56*got[k]==f*x for k,x in target.items())
    loss=Q(oracle,56)-Q(paid,f)
    assert 336*loss==expected(w,letter,p,q)
    total+=mult*loss;count+=mult;best=max(best,loss)
  assert count==5**7 and best==Q(17,252) and total/count==Q(48,15625)
  assert len(seen)==n and rank(pure)==160
  if not j0:print('center or point',stats,'pure rank 160, full branch rank',rank(branches),'routing rank',rank(T.values()))
  print('PASS',tag,j0,'3150 histories, all states reached, peak 17/252, mean 48/15625',flush=True)
 assert all(minima.values())
 print('PASS',tag,'affine cells',len(data),'common minimizers',len(minima),'no varying transition to a varying label')
if __name__=='__main__':
 early=pref()
 for key in ('machine190','star190','path190','affine191'):inspect(key,*early)
