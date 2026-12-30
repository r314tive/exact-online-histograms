"""Independent audit against serialized input and witness tables. No local imports."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
from math import lcm,comb,factorial,prod
from itertools import combinations as choose,combinations_with_replacement as multi,product
from functools import cache
import json,sys,os,platform
if not __debug__: raise SystemExit('enable assertions')
print(sys.version,platform.system(),platform.machine())
src=Path(__file__).resolve().parents[2]
A=tuple(range(5));I=A[1:];Y=list(multi(A,5));V=list(multi(A,4))
U={i:tuple(k for k in A if k!=i) for i in A}
K=dict(zip(I,[44,33,26,20]))
H={k+1 for k in K.values()}
def read(path):
 data=(src/path).read_bytes()
 print(sha256(data).hexdigest(),path,flush=True)
 def unique(p):
  assert len(dict(p))==len(p)
  return dict(p)
 return json.loads(data,object_pairs_hook=unique)
def W(*a):return tuple(sorted(a))
def dot(*parts):
 out=Counter()
 for a,r in parts:
  for t,x in r.items():out[t]+=a*x
 return {t:x for t,x in out.items() if x}
def rankexact(matrix):
 pivots={}
 for row in sorted(matrix,key=len):
  z={t:Q(x) for t,x in row.items() if x}
  while z:
   k=min(z)
   if k not in pivots:
    pivots[k]={t:x/z[k] for t,x in z.items()};break
   z=dot((1,z),(-z[k],pivots[k]))
 return len(pivots)
def graphcount():
 pairs=list(choose(I,2));hits=Counter();score=defaultdict(set)
 for edges in range(3,7):
  for E in choose(pairs,edges):
   adj={v:{sum(x)-v for x in E if v in x} for v in I}
   if not all(adj.values()):continue
   for n in range(4):
    for D0 in choose(I,n):
     D=set(D0)
     total=8+4+(4-n)+sum(len(L&D)+bool(L-D) for L in adj.values())
     assert total==20-n+sum(len(L&D)-int(L<=D) for L in adj.values())
     score[edges,n].add(total)
     if total==19:hits[edges,n,max(map(len,adj.values()))]+=1
 print('Graph table by edge count, D size', {e:[min(score[e,n]) for n in range(4)] for e in range(3,7)})
 print('Equalities by edge count, |D|, max degree',dict(hits))
 assert sum(hits.values())==104 and sum(x for (e,n,d),x in hits.items() if d==3)==32
 assert min(map(min,score.values()))==19 and all(e==3 for e,n,d in hits)
graphcount()
def kernel(layer,next0=False):
 p='next_' if next0 else ''
 out={}
 for i,row in enumerate(layer):
  assert len(row[p+'read'])==5
  for c,v in enumerate([row[p+'skip'],*row[p+'read']],-1):
   out[i,c]={int(t):Q(x) for t,x in v.items()}
   assert all(x>0 for x in out[i,c].values())
   if c>=0:assert sum(out[i,-1].values())+sum(out[i,c].values())==1
 return out
def integral(r):
 scale=lcm(*(q.denominator for d in r.values() for q in d.values()))
 return {t:{v:int(q*scale) for v,q in d.items()} for t,d in r.items()},scale
def old(c,y):
 u=list(Y[y]);u.remove(c);return tuple(u)
def decoder(last):
 return {i:{(c,old(c,y) if c>=0 else Y[y]):x for c in (-1,*A) for y,x in last[i,c].items()} for i,c0 in last if c0==-1}
def split(row):
 residual=row.copy();pre={}
 for v in {v for c,v in row if c>=0}:
  z=min(row.get((c,v),0) for c in A)
  if z:
   pre[-2,v]=z
   for c in A:
    residual[c,v]-=z
    if not residual[c,v]:del residual[c,v]
 return residual|pre
def projection(row):return {k:x for k,x in row.items() if k[0]>=0 or k==(-1,A)}
@cache
def target(z):
 full={c:Counter(choose(W(*z,c),5)) for c in A}
 skip=full[0].copy()
 for c in I:skip &= full[c]
 r={(-1,v):x for v,x in skip.items()}
 for c in A:
  for y,x in (full[c]-skip).items():r[c,old(c,Y.index(y))]=x
 minmass=sum(x for (c,v),x in split(r).items() if c==-2)
 if len(z)==7:
  phi=min(prod(z.count(a) for a in u) for u in U.values())
  assert minmass==35-5*phi
 return r,minmass,comb(len(z)+1,5)
def checklaw(row,scale,z):
 targetrow,pre,d=target(W(*z))
 assert row.keys()==targetrow.keys()
 assert all(row[k]*d==x*scale for k,x in targetrow.items())
 return Q(pre,d)
doc=read('exact/data/machine179.json')
prefix,middle,last=doc['layers']
mu0,D=integral(kernel(prefix,True))
early,dm=integral(kernel(middle));mid=decoder(early)
early0,d0=integral(kernel(prefix));f0=decoder(early0)
hist=[]
for i,h in enumerate(Y):
 assert checklaw(f0[i],d0,h)==Q(sum(x for (c,v),x in split(f0[i]).items() if c==-2),d0)
 mult=factorial(5)//prod(factorial(h.count(c)) for c in A)
 for a in A:
  mu=dot((1,mu0[i,-1]),(1,mu0[i,a]))
  assert sum(mu.values())==D
  w=h+(a,)
  r=dot(*((t,mid[s]) for s,t in mu.items()))
  p0=checklaw(r,D*dm,w)
  assert p0==Q(sum(u*x for s,u in mu.items() for (c,v),x in split(mid[s]).items() if c==-2),D*dm)
  hist.extend((w,b,mu,mult) for b in A)
assert {s for w,b,mu,m in hist for s in mu}==set(range(179))
assert len(hist)==3150 and sum(m for w,b,mu,m in hist)==5**7
print('PASS first two stopping laws, maximal preparation and all 179 middle states')
def expected(w,b,p,q):
 if len(set(w))==5:
  j=next(j for j in A if w.count(j)==2)
  if j==0:return Q(68,3) if b==0 else 4
  return Q(32 if w[-1] in (0,j) else 16,3) if b==j else 0
 if len(set(w))==4 and w.count(0)>=2:
  j=next(j for j in I if j not in w)
  return Q(w.count(0),3)*(4*p[j-1]+(8+q[j-1] if b==0 else Q(7,2) if b==j else 4))
 return 0
def unit(i):return tuple(Q(k==i) for k in I)
bar=(Q(1,4),)*4
md=(Q(1,2),Q(1,2),Q(),Q())
def evaluate(tr,last,pq=None):
 assert all(sum(x.values())*dm==sum(early[k].values()) for k,x in tr.items())
 T,t=integral(tr);L,l=integral(last);R=decoder(L)
 assert {j for row in T.values() for j in row}==set(R)
 assert all(sum(R[i].get((c,v),0) for v in V)+sum(L[i,-1].values())==l for i in R for c in A)
 labels={i:split(v) for i,v in R.items()}
 raw={ab:dot(*((u,R[i]) for i,u in row.items())) for ab,row in T.items() if row}
 factors={ab:dot(*((u,labels[i]) for i,u in row.items())) for ab,row in T.items() if row}
 prep={ab:sum(x for (c,v),x in r.items() if c==-2) for ab,r in factors.items()}
 fees={}
 for w,b,mu,m in hist:
  wl=[(z,(s,c)) for s,z in mu.items() for c in (-1,b) if (s,c) in raw]
  row=dot(*((z,raw[k]) for z,k in wl))
  oracle=checklaw(row,D*t*l,(*w,b))
  loss=oracle-Q(sum(z*prep[k] for z,k in wl),D*t*l)
  assert loss>=0
  fees[w,b]=loss
  if pq:assert loss*336==expected(w,b,*pq)
 if pq:
  assert max(fees.values())==Q(17,252)
  assert sum(m*fees[w,b] for w,b,u,m in hist)/5**7==Q(48,15625)
  assert len(factors)==1049
 return fees,labels,factors,raw,t*l,T
def get(path):
 d=read(path);a,b,c=d['layers']
 assert d['k']==5 and a==prefix and kernel(b)==kernel(middle)
 return kernel(b,True),kernel(c)
f0,*_=evaluate(kernel(middle,True),kernel(last))
fs,*_=evaluate(*get('constrained/swap179.json'))
def compare(f):
 return (sum(m*f[w,b] for w,b,u,m in hist)/5**7,sum(5*m for w,b,u,m in hist if f[w,b]<f0[w,b]),sum(5*m for w,b,u,m in hist if f[w,b]>f0[w,b]))
assert compare(fs)==(Q(554,171875),5400,0)
print('PASS swap179',compare(fs))
for p,ref in ((bar,(33600,0)),(unit(2),(56700,16500)),(md,(40200,33000))):
 fee={(w,b):Q(expected(w,b,p,bar),336) for w,b,u,m in hist}
 assert compare(fee)==(Q(48,15625),*ref)
 print('PASS Table 1',compare(fee))
for tag,ps in (('affine191',[unit(i) for i in I]),('star190',[unit(2)]),('path190',[md])):
 name='unrestricted/critique30/'+tag
 alpha,beta=get(name+'.json')
 axes=read(name+'-axes.json')
 changes={}
 for g,i,c,j,*z in axes:
  key=g,i,c,j
  assert key not in changes and j in [alpha,beta][g][i,c]
  a=list(map(Q,z)); assert sum(a[:4])==sum(a[4:])==0 and any(a)
  changes[key]=a
 moving={i for g,i,c,j in changes if g}
 assert not moving & {j for g,i,c,j in changes if not g}
 movingrows={(i,c) for g,i,c,j in changes if not g}
 if tag=='affine191':assert movingrows=={(i,-1) for i in H}
 print('varying transitions',sorted(movingrows))
 minima={};stable=None;purelabels=None;fzero={};masks=0
 for p,q in product(ps,[unit(i) for i in I]):
  tr={k:v.copy() for k,v in alpha.items()};end={k:v.copy() for k,v in beta.items()}
  for (g,i,c,j),z in changes.items():
   row=(tr,end)[g][i,c]
   row[j]+=sum(x*y for x,y in zip(p+q,z))
   assert row[j]>=0
   if not row[j]:del row[j]
  assert all(sum(end[i,b].values())+sum(end[i,-1].values())==1 for i,b in end if b>=0)
  fees,labels,factors,raw,scale,T=evaluate(tr,end,(p,q))
  pure={i for i in labels if not projection(labels[i])}
  if purelabels is None:purelabels=pure
  assert purelabels==pure and len(pure)==160
  for i in moving:
   rr=labels[i]
   for v in V:
    allowed={c for c in A if (c,v) not in rr}
    minima.setdefault((i,v),set(A)).intersection_update(allowed)
  assert all(minima.values())
  assert all(split(raw[k])==factors[k] for k in factors)
  for ab,r in factors.items():
   for c,v in projection(r):
    if c>=0:fzero.setdefault((ab,v),set(A)).discard(c)
  assert all(fzero.values())
  if tag=='affine191':
   fixed={ab:r for ab,r in factors.items() if not projection(r) and ab not in {(s,-1) for s in H}}
   assert len(fixed)==922
   if stable is None:
    stable=(fixed,scale)
    assert rankexact(fixed.values())==160
   assert fixed.keys()==stable[0].keys()
   for ab,r in fixed.items():assert dot((stable[1],r),(-scale,stable[0][ab]))=={}
   for i,j in choose(I,2):
    v=W(0,0,*(set(I)-{i,j}))
    assert Q(factors[K[i],-1].get((i,v),0)*56,scale)==Q(224,123)*(p[i-1]+p[j-1])
   fixedreach={j for ab,r in T.items() if ab not in {(s,-1) for s in H} for j in r}
   assert fixedreach==set(labels)
   for i in H:
    assert not projection(factors[i,-1]) and sum(tr[i,-1].values())==Q(8,23)
   # Every original label remains reached even with all 4 rows absent.
   for mask in range(16):
    targets={i for k,i in enumerate(sorted(H)) if mask&(1<<k)}
    reachable={j for (i,c),r in T.items() if c!=-1 or i not in targets for j in r}
    assert reachable==set(labels) and all(tr[i,-1] for i in targets)
    masks+=1
 print('PASS',tag,len(ps)*4,'vertices','minima on changing labels',len(minima),'residual-only branch pairs',len(fzero),'mask configurations',masks,flush=True)
for path,pq,kind in [('unrestricted/pure-review/machine-pure148-total271.json',(bar,bar),'pure148'),('unrestricted/merge148/joint190.json',(unit(2),unit(2)),'joint190')]:
 fees,labels,factors,raw,scale,T=evaluate(*get(path),pq)
 pure={k:v for k,v in factors.items() if not projection(v)}
 assert len(pure)==926 and len({j for k in pure for j in T[k]})==(148 if kind=='pure148' else 160)
 assert rankexact(pure.values())==148
 print('PASS',kind,'pure factor rank 148, other labels',sum(bool(projection(z)) for z in labels.values()),flush=True)
 if kind=='joint190':
  assert rankexact([projection(z) for z in factors.values()])==23
  assert rankexact(factors.values())==180
  print('PASS joint190 projected rank 23, full rank 180')
