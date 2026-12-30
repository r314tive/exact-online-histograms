"""Integer replay adapted from ../confined188/independent.py for maximum.json.gz. No generator imported."""
from pathlib import Path
import os,sys,math,itertools as it,hashlib,json,gzip,platform
from collections import Counter
from fractions import Fraction as Q
from functools import cache
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
A=tuple(range(5));I=A[1:]
Y=list(it.combinations_with_replacement(A,5));V=list(it.combinations_with_replacement(A,4))
idx={v:i for i,v in enumerate(Y)}
add=lambda v,c:idx[tuple(sorted(v+(c,)))]
def load(p):
 data=p.read_bytes()
 def distinct(pairs):
  assert len(pairs)==len(dict(pairs))
  return dict(pairs)
 print('input',p.name,len(data),hashlib.sha256(data).hexdigest())
 return json.loads(gzip.decompress(data)if p.suffix=='.gz'else data,object_pairs_hook=distinct)
def lawsets(row):
 yield -1,row['skip']
 yield from enumerate(row['read'])
def event(r,l,c,t):return (l,c,t)
@cache
def target(old):
 # Multiply the exact law by C(n+1,5), then extract the largest common skip.
 base=Counter(idx[p]for p in it.combinations(old,5))
 pre=Counter(it.combinations(old,4))
 by=[base+Counter({add(p,c):x for p,x in pre.items()})for c in A]
 skip=by[0].copy()
 for y in by:skip &= y
 # Read input c contributes to counts containing c.
 return [{j:v for j,v in x.items()}for x in [skip,*(y-skip for y in by)]],math.comb(len(old)+1,5)
def check(path,z):
 doc,axes=path if isinstance(path,tuple)else load(Path(path))
 w=load(wd.parents[1]/'exact/data/machine179.json')
 assert set(doc)=={'layers','k'} and doc['k']==5
 assert list(map(len,doc['layers']))==[126,179,188]
 assert doc['layers'][0]==w['layers'][0]
 print('changed seventh laws',sum(list(lawsets(a))!=list(lawsets(b))for a,b in zip(doc['layers'][1],w['layers'][1],strict=True)))
 d=17*z/12;eps=2*d/z-2
 print('D,d,eps',z,d,eps)
 denom=1
 for layer in doc['layers']:
  for r in layer:
   for name,g in r.items():
    for row in ([g] if name.endswith('skip')else g):
     for x in row.values():denom=math.lcm(denom,Q(x).denominator)
 for a in axes:
  for x in a[4:]:denom=math.lcm(denom,Q(x).denominator)
 def integer(x):
  b=Q(x)*denom
  assert b.denominator==1
  return b.numerator
 Z=(0,)*8
 dirs={}
 for t,l,c,j,*vals in axes:
  assert t==1 and 0<=l<188 and c in (-1,*A)and 0<=j<126 and len(vals)==8 and (l,c,j) not in dirs
  v=tuple(map(integer,vals))
  assert any(v)and sum(v[:4])==sum(v[4:])==0
  dirs[l,c,j]=v
 sizes=[126,179,188]
 laws=[];trans=[]
 for b,layer in enumerate(doc['layers']):
  laws.append({});trans.append({})
  for l,r in enumerate(layer):
   assert set(r)==({'skip','read'}if b==2 else {'skip','read','next_skip','next_read'})
   assert len(r['read'])==5 and (b==2 or len(r['next_read'])==5)
   for c,u in lawsets(r):
    y={int(k):integer(v)for k,v in u.items()}
    assert len(y)==len(u) and all(0<=j<126 and v>0 and(c==-1 or c in Y[j])for j,v in y.items())
    t=sum(y.values())
    if c==-1:u0=t
    else:assert t+u0==denom
    laws[b][l,c]=y
    if b<2:
     q=r['next_skip']if c<0 else r['next_read'][c]
     x={int(k):integer(v)for k,v in q.items()}
     assert len(x)==len(q)and all(0<=j<sizes[b+1]and v>0 for j,v in x.items())and sum(x.values())==t
     if c<0:skip=Counter(x)
     else:trans[b][l,c]=skip+Counter(x)
 assert all(j in laws[2][l,c]for l,c,j in dirs)
 def vals(l,c,j):
  t=laws[2][l,c].get(j,0);axes0=dirs.get((l,c,j),Z)
  return [t+axes0[p]+axes0[q]for p,q in it.product(range(4),range(4,8))]
 prep={};pm=set();qm=set();dist=[0,0];slope=0;slots={};pp={};qq={}
 for l in range(188):
  corners={}
  for c in (-1,*A):
   sm=[0]*16
   for j in laws[2][l,c]:
    x=vals(l,c,j);assert min(x)>=0
    corners[c,j]=x
    sm=[a+b for a,b in zip(sm,x)]
   if c<0:a0=sm
   else:assert all(u+v==denom for u,v in zip(a0,sm))
  prep[l]=[0]*16
  for v in V:
   rr=[corners.get((c,add(v,c)),[0]*16)for c in A]
   m=list(map(min,zip(*rr)));assert m in rr
   prep[l]=[a+b for a,b in zip(prep[l],m)]
   if any(m):slots[l,v]=m
  for j in set.union(*(set(laws[2][l,c])for c in (-1,*A))):
   assert [0]*16 in [corners.get((c,j),[0]*16)for c in A]
  for c in A:
   events=laws[2][l,c].keys()|laws[2][l,-1].keys()
   row={j:tuple(sum(x)for x in zip(dirs.get((l,c,j),Z),dirs.get((l,-1,j),Z)))for j in events}
   ds=[max(sum(abs(x[a]-x[b])for x in row.values())for a,b in it.combinations(range(t,t+4),2))for t in (0,4)]
   if ds[0]:pm.add(l)
   if ds[1]:qm.add(l)
   slope=max(slope,sum(ds))
   pp[l]=max(pp.get(l,0),Q(ds[0],2*denom))
   qq[l]=max(qq.get(l,0),Q(ds[1],2*denom))
   dist=list(map(max,zip(dist,ds)))
 assert len(pm)==14 and len(qm)==8 and len(pm|qm)==21 and pm&qm=={168}
 assert qm=={167,168,172,173,177,178,182,183}
 assert pm=={166,168,169,170,171,174,175,176,179,180,181,184,185,186}
 lp,lq=[Q(v,2*denom)for v in dist]
 assert lp==Q(1,7) and lq==Q(139,145) and slope==dist[1] and qq[172]==lq
 print('PASS simultaneous minima',188*70,'prices',len(pm),len(pm|qm),'Lp,Lq',lp,lq)
 print('rho slopes',pp[168],qq[168], 'sum',pp[168]+qq[168])
 assert pp[168]==Q(7,270)and qq[168]==Q(1,5) and pp[168]+qq[168]<lq
 assert max(pp[l]for l in pm-{170,175,180,185,186})==Q(1,16)
 assert max(qq[l]for l in (168,173,178,183))==Q(139,270)
 mids=doc['layers'][1]
 starts=[44,33,26,20]
 def coeff(s,b):
  r=mids[s]
  return {int(l):Q(f)for l,f in (r['next_skip']if b<0 else r['next_read'][b]).items()}
 def uses(l):
  return {(s,b)for s in range(179)for b in range(-1,5)if l in coeff(s,b)}
 firstQ=Q(123,2);scale=Q(69)
 assert uses(186)=={(44,0),(45,-1)} and uses(168)=={(45,0)}
 assert scale*coeff(45,0)[168]==45
 w=Q(5,6)*z;n=Q(7,12)*z
 assert firstQ*coeff(44,0)[186]==n==scale*coeff(45,-1)[186]
 assert pp[186]*n==Q(7,6)and pp[170]*w==Q(5,3)
 assert 6*(w+n)*lp==17 and n+w==d
 vt=lambda *v:tuple(sorted(v))
 def v(i,j):return vt(0,0,*(t for t in I if t not in(i,j)))
 def prep_at(l,key,p,q):return Q(slots.get((l,key),[0]*16)[4*(p-1)+q-1],denom)
 def weighted(s,c,sc,key,p,q):return sc*sum(a*prep_at(l,key,p,q)for l,a in coeff(s,c).items())
 def skip(s,c,sc,key,p,q):return sc*sum(a*Q(vals(l,-1,idx[key])[4*(p-1)+q-1],denom)for l,a in coeff(s,c).items())
 centers={}
 for i,s in enumerate(starts,1):
  label=165+5*i;N0=label-3
  U=vt(*(t for t in A if t!=i)); W=vt(0,*U)
  assert uses(label)=={(s,0)}|{(s+1,j)for j in I if j!=i}
  assert uses(N0)=={(s,0)}
  mass=firstQ*coeff(s,0)[label]
  m=firstQ*coeff(s,0)[N0]
  assert mass+m+(n if i==1 else 0)==Q(75,2)-(Q(34,12)if i==2 else 0)
  assert qq[N0]*m>=Q(3,4)
  assert mass==w if i==1 else (mass in (Q(21,2),(z+7)/2)and pp[label]*mass==Q(3,2))
  for j in I:
   if j==i:continue
   assert scale*coeff(s+1,j)[label]==mass
   amounts=set()
   for p,q in it.product(I,I):
    a=weighted(s+1,i,scale,U,p,q)
    b=skip(s+1,i,scale,W,p,q)
    assert a==(2 if i==1 else 0)
    assert b==(Q(1,3)if i==1 and p!=1 else 0)
    u=weighted(s+1,j,scale,v(i,j),p,q)
    assert weighted(s+1,i,scale,v(i,j),p,q)==u==mass*prep_at(label,v(i,j),p,q)
    if i==1:
     assert u==(0 if p==j else Q(1,3))
     h=weighted(s+1,-1,scale,v(i,j),p,q)
     low=weighted(s+1,-1,scale,v(i,j),j,q)
     amount=n*prep_at(186,v(i,j),p,q)
     base=n*prep_at(186,v(i,j),j,q)
     counter=45*(prep_at(168,v(i,j),j,q)-prep_at(168,v(i,j),p,q))
     assert counter==h-low==amount-base==(Q(2,3)if p==1 else 0 if p==j else Q(7,6))
     if z in (14,4) or z==Q(126,17) and firstQ*coeff(starts[1],0)[175]==Q(21,2):
      fixedV=Q(11,6)if z!=4 and j==2 else Q(0)
      assert base==fixedV
      assert n*prep_at(186,U,p,q)==n-Q(7,3)-(Q(11,6)if z!=4 else 0)
     offset=4*(p-1)+q-1
     assert n*Q(vals(186,-1,idx[W])[offset],denom)==Q(p==1,3)
     assert w*Q(vals(170,-1,idx[W])[offset],denom)==w-Q(8+(p==1),3)
    else:
     assert u==(0 if p==j else 1 if p==i else Q(3,2))
    amounts.add(sum(weighted(s+2,j,Q(45,2),vt(0,j,j,x),p,q)for x in I if x not in(i,j)))
   assert len(amounts)==1
   centers[i,j]=amounts.pop()
 assert {(i,j)for (i,j),value in centers.items() if not value}=={(1,j)for j in (2,3,4)}
 print('PASS sole centre r=1, t(e_r)=1, t(e_j)=2/3, A=V=0, K0=3, w,n',w,n,'six inequalities tight')
 assert set(centers.values())=={Q(0),Q(9),Q(21,2),Q(15,2)}
 print('Y scaled by 45/112 on T',[(k,str(t))for k,t in centers.items()])
 early={l:sum(min(r.get(add(v,c),0)for c,r in enumerate([laws[1][l,h]for h in A]))for v in V)for l in range(179)}
 def test(hist,b,x):
  rows,n=target(hist)
  scale=denom**(b+1)
  if b==1:
   prof=sum(x[l]*early[l]for l in x)
   assert prof*n==scale*sum(min(rows[c+1].get(add(v,c),0)for c in A)for v in V)
  for c,t in zip((-1,*A),rows,strict=True):
   sums=Counter();dd={}
   for l,k in x.items():
    for j,f in laws[b][l,c].items():
     sums[j]+=f*k
     if b==2 and (l,c,j) in dirs:
      dst=dd.setdefault(j,[0]*8)
      for h,v in enumerate(dirs[l,c,j]):dst[h]+=k*v
   assert not any(any(h)for h in dd.values())
   assert sums.keys()==t.keys() and all(v*n==t[j]*scale for j,v in sums.items())
 def mul(x,b,c):
  r=Counter()
  for l,v in x.items():
   for k,a in trans[b][l,c].items():r[k]+=a*v
  return r
 seen=[set(),set(),set()];tests=[0,0,0];tot=[0]*16;peak=[0]*16;U=denom**3
 for i,v in enumerate(Y):
  seen[0].add(i);test(v,0,{i:1})
  weight=math.factorial(5)//math.prod(math.factorial(k)for k in Counter(v).values())
  tests[0]+=5*weight
  for a in A:
   six=tuple(sorted(v+(a,)))
   mu=mul({i:1},0,a)
   seen[1].update(mu);test(six,1,mu);tests[1]+=5*weight
   for b in A:
    seven=tuple(sorted(six+(b,)))
    nu=mul(mu,1,b)
    seen[2].update(nu);test(seven,2,nu);tests[2]+=5*weight
    m=Counter(it.combinations(seven,4));full=sum(m.values())-5*min(m[tuple(j for j in A if j!=h)]for h in A)
    for h,(p,q)in enumerate(it.product(I,I)):
     act=sum(k*prep[l][h]for l,k in nu.items())
     deficit=(full*U-56*act)*36
     want=0
     if len(set(six))==5:
      rep=next(k for k in A if six.count(k)==2)
      if not rep:want=136 if not b else 24
      elif b==rep:want=64 if a in (0,rep)else 32
     elif six.count(0)>=2 and len(set(six))==4:
      r=next(k for k in I if k not in six)
      want=six.count(0)*(8*(p==r)+(16+2*(q==r)if not b else 7 if b==r else 8))
     assert deficit==want*U
     tot[h]+=want*weight;peak[h]=max(peak[h],want)
 assert list(map(len,seen))==sizes and tests==[5**k for k in (6,7,8)]
 assert {Q(t,2016*5**7)for t in tot}=={Q(48,15625)} and {Q(t,2016)for t in peak}=={Q(17,252)}
 print('PASS seventh preparation loss zero for 630 prefixes')
 print('PASS exact minimum-read stops',tests,'reachable',sizes,'3150 x 16 deficits, mean 48/15625 peak 17/252')

if __name__=='__main__':
 import resource
 print(sys.version,platform.platform(),platform.machine(),os.nice(0))
 print('self',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 check(wd/'maximum.json.gz',Q(14))
 print('maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
