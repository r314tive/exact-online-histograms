"""Integer replay adapted from ../confined188/independent.py for the price-21 family. No generator imported."""
from pathlib import Path
import os,sys,math,itertools as it,hashlib,json,gzip,platform
from collections import Counter
from fractions import Fraction as Q
from functools import cache
assert __debug__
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
def check(path,centre,a,t,z,w,n):
 doc,axes=path if isinstance(path,tuple)else load(Path(path))
 machine=load(wd.parents[1]/'exact/data/machine179.json')
 assert set(doc)=={'layers','k'} and doc['k']==5
 assert list(map(len,doc['layers']))==[126,179,188]
 assert doc['layers'][0]==machine['layers'][0]
 print('changed seventh laws',sum(list(lawsets(a))!=list(lawsets(b))for a,b in zip(doc['layers'][1],machine['layers'][1],strict=True)))
 d=max(centre,a,w+n)
 print('cap',d,'T',t,'delta',z,'w n',w,n,'centre',centre,'other',a)
 denom=1
 for layer in doc['layers']:
  for r in layer:
   for name,g in r.items():
    for row in ([g] if name.endswith('skip')else g):
     for x in row.values():denom=math.lcm(denom,Q(x).denominator)
 for axis in axes:
  for x in axis[4:]:denom=math.lcm(denom,Q(x).denominator)
 def integer(x):
  b=Q(x)*denom
  assert b.denominator==1
  return b.numerator
 Z=(0,)*8
 dirs={}
 for layerid,l,c,j,*vals in axes:
  assert layerid==1 and 0<=l<188 and c in (-1,*A)and 0<=j<126 and len(vals)==8 and (l,c,j) not in dirs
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
    total=sum(y.values())
    if c==-1:u0=total
    else:assert total+u0==denom
    laws[b][l,c]=y
    if b<2:
     q=r['next_skip']if c<0 else r['next_read'][c]
     x={int(k):integer(v)for k,v in q.items()}
     assert len(x)==len(q)and all(0<=j<sizes[b+1]and v>0 for j,v in x.items())and sum(x.values())==total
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
 assert len(pm)==14 and len(qm)==8 and len(pm|qm)==21 and pm&qm=={173}
 assert qm=={167,168,172,173,177,178,182,183}
 assert pm=={166,173,169,170,171,174,175,176,179,180,181,184,185,186}
 lp,lq=[Q(v,2*denom)for v in dist]
 lev={170:Q(5,2)-z,175:max(Q(3,2)-t/2+z,Q(3,2)+t/6+z/3),180:Q(5,2)+z,185:Q(5,2)+z,186:1+t/2}
 weights={170:centre,175:w,180:a,185:a,186:n}
 assert lp==max(lev[k]/weights[k]for k in lev) and lq==Q(3)/(150-4*d)and slope==dist[0]
 assert all(pp[k]*weights[k]==v for k,v in lev.items())
 print('PASS simultaneous minima',188*70,'prices',len(pm),len(pm|qm),'Lp,Lq',lp,lq)
 assert max(pp[l]for l in pm-set(lev))<=Q(7,64)
 assert max(qq[l]for l in (168,173,178,183))==Q(1,60)
 mids=doc['layers'][1]
 starts=[44,33,26,20]
 def coeff(s,b):
  r=mids[s]
  return {int(l):Q(f)for l,f in (r['next_skip']if b<0 else r['next_read'][b]).items()}
 def uses(l):
  return {(s,b)for s in range(179)for b in range(-1,5)if l in coeff(s,b)}
 firstQ=Q(123,2);scale=Q(69)
 assert uses(186)=={(33,0),(34,-1)} and uses(173)=={(34,0)}
 assert scale*coeff(34,0)[173]==45
 assert firstQ*coeff(33,0)[186]==n==scale*coeff(34,-1)[186]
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
  assert mass+m+(n if i==2 else 0)==Q(75,2)
  assert qq[N0]*m==Q(3,4) and mass==weights[label]
  for j in I:
   if j==i:continue
   assert scale*coeff(s+1,j)[label]==mass
   amounts=set()
   for p,q in it.product(I,I):
    u=weighted(s+1,i,scale,v(i,j),p,q)
    assert weighted(s+1,i,scale,U,p,q)==(2 if i==1 else t if i==2 else 0)
    assert not skip(s+1,i,scale,W,p,q)
    assert weighted(s+1,j,scale,v(i,j),p,q)==u==mass*prep_at(label,v(i,j),p,q)
    if i==1:
     if j==2:want=1 if p==1 else 0 if p==2 else Q(1,2)+z
     else:want=0 if p in (1,j) else Q(1,2) if p==2 else Q(1,2)-z
    elif i==2:
     if p==j:want=0
     elif p==2:want=1-t/3+(z/3 if j!=1 else -2*z/3)
     elif p==1:want=Q(3,2)-t/2
     else:want=Q(3,2)-t/2+(z if j!=1 else -z)
    elif j==1:want=0 if p in (i,1)else Q(3,2)+(0 if p==2 else z)
    elif j==2:want=2 if p==i else 0 if p==2 else Q(3,2)-(0 if p==1 else z)
    else:want=0 if p==j else 1 if p==i else Q(3,2)
    assert u==want,(i,j,p,u,want)
    h=weighted(s+1,-1,scale,v(i,j),p,q)
    h0={12:6,13:4,14:1,21:0,23:5,24:2,31:3,32:0,34:6,41:6,42:3,43:0}[10*i+j]
    g=0
    if i==2:
     g=n*prep_at(186,v(i,j),p,q)
     if p==2:assert g==(t/3+2*z/3 if j==1 else 1+t/3-z/3)
     else:assert g==(0 if j==p else 1+t/2)
     change=45*(prep_at(173,v(i,j),j,q)-prep_at(173,v(i,j),p,q))
     assert g==change
     assert n*prep_at(186,U,p,q)==n-2-t
    assert h==h0+g,(p,i,j,h,h0,g)
    amounts.add(sum(weighted(s+2,j,Q(45,2),vt(0,j,j,x),p,q)for x in I if x not in(i,j)))
   assert len(amounts)==1
   centers[i,j]=amounts.pop()
 assert {(i,j)for (i,j),value in centers.items() if not value}=={(1,j)for j in (2,3,4)}
 print('PASS sole centre i=1, variable H_2 only, g, T, z, all positions')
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
def run():
 print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
 for tag,a,t in [('A',Q(12),Q(0)),('B',Q(13),Q(0)),('C',Q(131,10),Q(1,5))]:
  for k in (0,1):
   check(wd/(tag+'-'+str(k)+'.json.gz'),Q(12),a,t,Q(k,8),Q(33,4),Q(5))
 for tag,c,a,t,z,w,n in [('low','25/3','25/3',0,0,5,'10/3'),('twelve',12,12,0,0,'36/5','24/5'),('thirteen',12,13,0,'1/10',8,5)]:
  check(wd/(tag+'.json.gz'),*map(Q,(c,a,t,z,w,n)))
 print('PASS all nine rational tables')
if __name__=='__main__':run()
