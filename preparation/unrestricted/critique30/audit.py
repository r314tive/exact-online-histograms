"""Reconstruct the projected hypotheses from machine179 and the mean-face dual only.
Python 3.10+ standard library. No LP code, optimizer or primal table is imported."""
from itertools import product, permutations, combinations, combinations_with_replacement
from functools import cache
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
from hashlib import sha256
from array import array
from math import gcd,lcm
import json
if not __debug__:raise SystemExit('enable assertions')
H=Path(__file__).resolve().parents[2]
A=tuple(range(5));I=A[1:]
def unique(t):
 d=dict(t);assert len(d)==len(t)
 return d
def read(n):
 r=(H/n).read_bytes()
 print(sha256(r).hexdigest(),n)
 return json.loads(r,object_pairs_hook=unique)
def canon(s):return tuple(sorted(s))
MULT=Counter(canon(x) for x in product(A,repeat=5))
Y=sorted(MULT)
X=list(combinations_with_replacement(A,4))
U=[tuple(i for i in A if i!=j) for j in A]
@cache
def law(z):
 # Equal-weight choices of five positions from z with one more letter c.
 t=[Counter(canon(x) for x in combinations((*z,c),5)) for c in A]
 skip=t[0].copy()
 for row in t[1:]:skip &= row
 demand={(-1,y):v for y,v in sorted(skip.items())}
 best=0
 for w in X:
  a=[]
  for c in A:
   y=canon((*w,c));n=t[c][y]-skip[y]
   if n:demand[c,w]=n
   a.append(n)
  best+=min(a)
 for c in A:assert sum(t[c].values())==sum(x for (j,w),x in demand.items() if j in (-1,c))
 return demand,best
def groups():
 D=read('exact/data/machine179.json')
 cols=[{} for s in range(179)]
 counts=Counter()
 for h,x in zip(Y,D['layers'][0],strict=True):
  for a in A:
   mu=Counter()
   for vec in (x['next_skip'],x['next_read'][a]):
    for k,v in vec.items():mu[int(k)]+=6*Q(v)
   assert min(mu.values())>0 and mu.total()==6
   for k,v in mu.items():cols[k][h,a]=v
   for b in A:counts[b,canon((*h,a,b)),tuple(sorted(mu.items()))]+=MULT[h]
 assert len(counts)==1070 and counts.total()==5**7 and all(cols)
 return cols,counts
def generator():
 cols,gr=groups()
 masses=[sum(map(Q,r['skip'].values())) for r in read('exact/data/machine179.json')['layers'][1]]
 perms=[]
 for ps in permutations(I):
  p=(0,*ps)
  def rename(w):return canon(p[x] for x in w)
  by={frozenset(r.items()):k for k,r in enumerate(cols)}
  s=tuple(by[frozenset(((rename(h),p[a]),v) for (h,a),v in t.items())] for t in cols)
  assert len(set(s))==179 and all(masses[k]==masses[ss] for k,ss in enumerate(s))
  perms.append((p,s))
 old={};support={}
 for b,z,mu in gr:
  w=list(z);w.remove(b);old[tuple(w),mu]=None
  legal=set(law(z)[0])
  for k,v in mu:
   for j in (b,-1):
    if (k,j) in support:support[k,j]&=legal
    else:support[k,j]=legal.copy()
 ids={};entries={}
 def ix(key):
  assert key not in ids
  n=len(ids);ids[key]=n
  return n
 for s in range(179):ix((s,))
 for (s,b),ok in sorted(support.items()):
  r=entries[s,b]={}
  for c,w in sorted(ok):r[c,w]=ix((s,b,c,w))
  for w in X:
   if all((c,w) in ok for c in A):r[-2,w]=ix((s,b,-2,w))
 top=ix(('max',))
 assert len(ids)==39177
 def rel(key):
  if key==('max',):return key
  if len(key)==1:return (ss[key[0]],)
  i,b,c,w=key
  return ss[i],p[b] if b>=0 else b,p[c] if c>=0 else c,canon(p[v] for v in w)
 maps=[]
 for p,ss in perms:
  tab=array('I',(ids[rel(key)] for key in ids))
  assert len(set(tab))==len(ids)
  maps.append(tab)
 orbit=[min(x) for x in zip(*maps)]
 assert len(set(orbit))==2506
 cert={int(k):Q(v) for k,v in read('constrained/mean-face.json').items()}
 assert len(cert)==1360
 cost=Counter();tot=0;allrows=set();eq=[];codemap={};witness=[];n=0
 def add(r,rhs,kind='eq'):
  nonlocal n
  n+=1
  lo=rhs if kind=='eq' else 0 if kind=='P' else None
  if kind=='eq':eq.append((r,rhs))
  allrows.add((lo,rhs,tuple(sorted(r.items()))))
  merged=Counter()
  for k,x in r.items():merged[orbit[k]]+=x
  h=(lo,rhs,tuple(sorted((k,x) for k,x in merged.items() if x)))
  if h not in codemap:
   j=len(codemap);codemap[h]=j
   if j in cert:witness.append((cert[j],lo,rhs,r))
 for w,mu in old:
  mass=sum(n for (c,v),n in law(w)[0].items() if c==-1)
  add(dict(mu),16*mass)
 for (s,b),r in entries.items():
  for c in A:add({k:1 for (d,v),k in r.items() if d<0 or d==c}|{s:(1 if b>=0 else -1)},56 if b>=0 else 0)
 for (b,z,mu),copies in gr.items():
  demand,best=law(z);prep={};values=defaultdict(dict)
  for s,a in mu:
   for u in (-1,b):
    for (c,v),j in entries[s,u].items():
     if c==-2:
      for g in A:values[g,v][j]=a
      prep[j]=a;cost[j]-=24*a*copies
     else:values[c,v][j]=a
  assert set(values)==set(demand)
  for key,val in demand.items():add(values[key],6*val)
  add(prep,6*best,'P');add({k:-x for k,x in prep.items()}|{top:-1},-6*best,'peak')
  tot+=6*best*copies
 assert (tot,n,len(eq),len(codemap),len(witness))==(15524250,59939,57799,3508,1360)
 cut=Q()
 for x,lo,hi,r in witness:
  cut+=x*(lo if x>0 else hi)
  for mp in maps:
   t=tuple(sorted((mp[k],v) for k,v in r.items()))
   assert (lo,hi,t) in allrows
   for i,v in t:cost[i]-=x*v
 assert cut==-15443610 and min(cost.values())>=0 and Q(tot+cut,336*5**7)==Q(48,15625)
 zero={k for k,v in cost.items() if v}
 assert len(zero)==28318
 print('PASS 24 x 1360 original inequalities, exact objective and 28318 forced zeros')
 return eq,zero,entries
def affine():
 eq,zero,entries=generator()
 rows=[{j:x for j,x in w.items() if j not in zero}|({-1:-v} if v else {}) for w,v in eq]
 del eq
 counts=Counter(k for t in rows for k in t)
 basis={};seq={}
 def reduce(row):
  # Fraction-valued forward elimination, with original affine constant in cell -1.
  u={k:Q(x) for k,x in row.items() if x}
  while True:
   p=min((k for k in u if k in seq),key=seq.get,default=None)
   if p is None:return u
   a=u.pop(p)
   for k,x in basis[p].items():
    y=u.get(k,0)-a*x
    if y:u[k]=y
    else:u.pop(k,None)
 for w in sorted(rows,key=len):
  u=reduce(w)
  if u:
   p=min((i for i in u if i>=0),key=lambda j:(counts[j],-j))
   a=u.pop(p);basis[p]={j:z/a for j,z in u.items()};seq[p]=len(seq)
 assert len(seq)==9024
 print('PASS affine equations, 57799 rows, 9024 pivots, independent Fraction elimination')
 sel={}
 for ab,d in entries.items():
  g={k:j for k,j in d.items() if j not in zero and reduce({j:1}) and (k[0]>=0 or k==(-1,A))}
  if g:sel[ab]=g
 assert len(sel)==123
 return sel,reduce
def facts():
 table,reduce=affine()
 def v(ab,c,w):return table[ab].get((c,w))
 def g(ab,c,j):return v(ab,c,U[j])
 def supp(ab,c):return {w for (k,w) in table[ab] if k==c}
 def eq(rhs,*pairs):
  z=Counter({-1:-rhs})
  for x,j in pairs:
   if j is not None:z[j]+=x
  assert not reduce(z),(rhs,pairs)
 def sl(ab,c,d=1):return [(d,v(ab,c,w)) for w in supp(ab,c)]
 def edge(i,j):return (0,0,*sorted(set(I)-{i,j}))
 def diag(ab):return {i for i in A if g(ab,i,i) is not None}
 K=dict(zip(I,(45,34,27,21)))
 M=lambda i:(K[i]-1,-1)
 P=lambda i:(K[i],0)
 N=lambda i:(K[i]-1,0)
 R=lambda i:(K[i],i%4+1)
 B=lambda i:(K[i],i)
 S=lambda ab:v(ab,-1,A)
 E={edge(i,j) for i,j in combinations(I,2)}
 T={(0,0,0,i) for i in I}
 m=Q(224,123);r=Q(112,69)
 special={M(i) for i in I}|{N(i) for i in I}|{(K[i],j) for i in I for j in A}
 assert len(special)==28 and special<=table.keys()
 ordinary=set(table)-special
 assert all(c<0 or w in U for ab in ordinary for c,w in table[ab])
 dg={ab for ab in ordinary if diag(ab)}
 off=ordinary-dg
 assert (len(dg),len(off))==(8,87)
 assert all(supp(ab,0)=={U[0]} and S(ab) is None for ab in dg)
 rho=[];edges=[]
 for i in I:
  j=i%4+1
  assert supp(M(i),i)<=E and supp(P(i),i)<=T
  assert not diag(M(i)) and not diag(P(i))
  for c in A:
   assert supp(M(i),c)<={U[i]}|{edge(i,l) for l in I if l not in (i,c)}
   assert supp(P(i),c)<={U[i]}|T
   assert not (supp(B(i),c)|supp(R(i),c))&T
   assert supp(B(i),c)&E<={edge(i,l) for l in I if l!=i}
  assert not supp(B(i),i)&E and U[i] not in supp(B(i),0)
  assert supp(N(i),i)==supp(R(i),i)=={U[i]}
  assert all(diag(z)=={i} and U[0] not in supp(z,0) for z in (N(i),R(i),B(i)))
  eq(m,(1,g(M(i),j,i)));eq(r,(1,g(P(i),j,i)))
  eq(m,*[(1,v(N(i),j,w)) for w in T])
  eq(r,(1,g(R(i),i,i)));eq(3*r/4,(1,g(B(i),i,i)))
  rho.append((1,g(R(i),0,i)))
  for c in A:
   eq(0,*sl(M(i),i),*sl(M(i),c,-1))
   eq(r,*sl(R(i),c))
  for j in I:
   if j==i:continue
   w=edge(i,j);u=v(M(i),i,w)
   if i<j:edges.append((1,u))
   eq(0,(1,u),(-1,v(M(j),j,w)))
   for ab in (R(i),B(i)):eq(0,(r,u),(-m,v(ab,j,w)))
 eq(3*m,*edges);eq(r,*rho)
 print('PASS 28 exceptional, 8 diagonal, 87 off; support, mass and graph constraints')
 # w has three zeros and misses i. For b != i nonzero there is no all-symbol skip.
 # Consequently d = sum over all free-reading masses times 6 mu.
 gr=groups()[1]
 for i in I:
  b=i%4+1
  z=canon((0,0,0,*[j for j in I if j!=i],b))
  mus=[mu for c,w,mu in gr if (w,c)==(z,b)]
  assert len(mus)==1
  weight={(s,k):x for s,x in mus[0] for k in (-1,b) if (s,k) in table}
  assert weight=={M(i):Q(123,112),R(i):Q(69,56)}
  assert weight[M(i)]*m==weight[R(i)]*r==2
  assert law(z)[1]==35
 print('PASS d=2+2 degree=4+4 p_i on all four test pasts')
 # Independently charge each vertex j by its budget of M_j labels.
 # One label for each disputed neighbor and at least one for all others if present.
 outcomes=Counter()
 for graph in product((False,True),repeat=6):
  pairs=[p for p,flag in zip(combinations(I,2),graph) if flag]
  if len(pairs)<3:continue
  links={j:set() for j in I}
  for i,j in pairs:links[i].add(j);links[j].add(i)
  if not all(links.values()):continue
  for size in range(4):
   for t in combinations(I,size):
    D=set(t)
    count=4+8+4-len(D)+sum(len(L&D)+bool(L-D) for L in links.values())
    assert count>=19
    if count==19:
     assert len(pairs)==3
     outcomes[len(D)]+=1
 print('PASS graph budgets; all cases with 19 lie on trees, by size of D',dict(outcomes))
 for i,k in zip(I,(119,129,132,141)):
  assert (k,i) in dg
  for j in I:eq(Q(4,9)*int(i!=j),(1,g((k,i),j,j)))
 for ab,amount,skip in (((22,4),Q(56,5),Q(56,5)),((75,-1),3,12)):
  assert ab in off;eq(skip,(1,S(ab)))
  for c,j in product(A,repeat=2):eq(amount*int(c!=j),(1,g(ab,c,j)))
 for i in I:
  a,b,d=(75,i),(K[i]-1,i),(132+2*i,-1)
  assert {a,b,d}<=off
  assert S(a)==S(d)==None
  assert all(U[i] not in supp(z,c) for z in (a,d) for c in A)
  eq(Q(1,2),(1,g(a,i,0)),(-Q(23,56),g(B(i),i,0)))
  eq(Q(9,2),(1,S(a)),(Q(41,112),S(b)))
  for c in A:
   eq(2,*sl(a,c));eq(Q(4,3),*sl(d,c));eq(2,*sl(b,c,Q(41,112)))
   for j in A:
    if c==j:continue
    weighted=((Q(3,4),g(a,c,j)),(Q(9,8),g(d,c,j)))
    if c!=i:eq(int(j!=i),*weighted)
    else:
     # This additional identity implies y_ij>=0, even though no sign is needed.
     assert (132+2*i,i) in dg
     eq(1,*weighted,(Q(9,8),g((132+2*i,i),i,j)))
    both=((1,g(a,c,j)),(Q(41,112),g(b,c,j)))
    if c==0:eq(Q(5,6),*both,(-Q(2,3)/r,g(R(j),0,j)))
    else:eq(Q(5,6) if j else Q(3,2),*both)
 print('PASS all C_i and V_i identities, including S and stronger y_ij>=0')
 print('PASS finite inputs of the 19 + 4 + 7 proof')
if __name__=='__main__':facts()
