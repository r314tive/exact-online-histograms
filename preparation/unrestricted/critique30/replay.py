"""Rebuild 190 from a rational branch array; no discovery solver, no other continuation."""
import sys,runpy,json
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multisets
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
H=here.parents[1]
A=tuple(range(5));I=A[1:]
Y=list(multisets(A,5)); X=list(multisets(A,4))
U=[tuple(j for j in A if j!=i) for i in A]
K=dict(zip(I,(45,34,27,21)))
M=lambda i:(K[i]-1,-1)
N=lambda i:(K[i]-1,0)
P=lambda i:(K[i],0)
R=lambda i:(K[i],i%4+1)
B=lambda i:(K[i],i)
m=Q(224,123);r=Q(112,69)
def nodup(items):
 assert len(items)==len(dict(items))
 return dict(items)
def get():
 bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
 doc=bare['env']['src']['simple']('machine179')
 lp,peak,obj,offset,cost=bare['formulate'](doc)
 inp=(here/'cert190.json').read_bytes()
 print(sha256(inp).hexdigest(),'cert190.json')
 j=json.loads(inp,object_pairs_hook=nodup)
 val={int(k):Q(v) for k,v in j.items()}
 assert len(val)==len(j)==8613 and max(val)<len(lp.var) and min(val)>=0 and min(val.values())>0
 dot=lambda T:sum(x*val.get(k,0) for k,x in T.items())
 assert all(lo<=dot(T)<=hi for T,(lo,hi) in zip(lp.rows,lp.bounds,strict=True))
 assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
 fees={(w,b):v-dot(a) for (w,b),(v,a,n) in cost.items()}
 p=[];q=[]
 for i in I:
  w=(0,0,0,*[j for j in I if j!=i])
  h=next(h for h,b in fees if sorted(h)==list(w) and b==i)
  z=(fees[h,i]-Q(7,2))/4
  p.append(z); q.append(fees[h,0]-8-4*z)
 assert sum(p)==sum(q)==1 and min(p+q)>=0
 print('profile p,q',*map(str,p),';',*map(str,q))
 rows=defaultdict(Counter)
 for k,key in enumerate(lp.var):
  if key[0]=='k':
   assert val.get(k,0)==56*sum(map(Q,doc['layers'][1][key[1]]['skip'].values()))
  elif k in val and len(key)==4:
   s,b,c,v=key
   if c>=0:
    t=list(Y[v]);t.remove(c);w=tuple(t)
   else:w=Y[v] if c==-1 else v
   assert not rows[s,b][c,w]
   rows[s,b][c,w]=val[k]
 assert len(rows)==1049
 print('PASS 59,939 exact constraints, prescribed middle decisions, 1049 positive branches')
 return doc,rows,p,q
def size(row):
 return sum(x for (c,w),x in row.items() if c<=0)
def terminal(row):
 a=size(row)
 assert a and min(row.values())>0
 def out(c):
  cells=Counter()
  for (j,w),x in row.items():
   if c==j==-1:cells[str(Y.index(w))]+=x/a
   if c>=0 and j in (-2,c):cells[str(Y.index(tuple(sorted((*w,c)))))]+=x/a
  return {k:str(t) for k,t in cells.items()}
 assert all(sum(x for (j,w),x in row.items() if j in (-1,-2,c))==a for c in A)
 assert all(min(row.get((c,w),0) for c in A)==0 for w in X)
 return {'skip':out(-1),'read':[out(c) for c in A]}
def pure(row):
 return all(c<0 and w!=A for c,w in row)
def bundle(y):
 z={(-1,y):Q(1)}
 for i in set(y):
  w=list(y);w.remove(i);w=tuple(w)
  if len(set(w))<3:z[-2,w]=Q(y.count(i),3)
 return z
def mats():
 def y(i,j):
  if j==i:return Q()
  if i==1:return Q(1,4)
  return Q(int(j==1))
 def mat(fn):
  return {(c,U[j]):Q(x) for c in A for j in A if (x:=fn(c,j))}
 def Wi(i,c,j):return int(j==i) if c!=i else y(i,j)
 def W0(c,j):return int(j==1) if c==0 else int(j==0)
 def C(c,j):return int(c!=j)-Wi(1,c,j)
 def T(c,j):return Q(5,6)*int(c!=j)+Q(2,3)*(W0(c,j)-C(c,j))
 L={('d',i):mat(lambda c,j:int(c==j) if c!=i else y(i,j)) for i in I}
 L['C']=mat(C);L['T']=mat(T);L['h',1]=mat(W0)
 for i in I[1:]:L['h',i]=mat(lambda c,j:Wi(i,c,j))
 return L
def all_labels(rows):
 L={('skip',y):bundle(y) for y in Y if y!=A}
 L.update({('prep',w):{(-2,w):Q(1)} for w in X if len(set(w))>=3})
 assert len(L)==160 and all(pure(u) for u in L.values())
 L['S']={(-1,A):Q(1)}
 L.update(mats())
 assert len(L)==171
 def free(ab):return {(c,w):x for (c,w),x in rows[ab].items() if c>=0}
 for i in I:
  L[M(i)]=free(M(i));L[N(i)]=dict(rows[N(i)]);L[P(i)]=dict(rows[P(i)])
  L[R(i)]=free(R(i))
  if i!=2:L[B(i)]=free(B(i))
 assert len(L)==190 and sum(not pure(z) for z in L.values())==30
 return L
def factor(ab,row,L):
 w=Counter(row);route=Counter()
 def take(key,x=1):
  assert x>=0,(ab,key,x)
  if x:
   route[key]+=x
   for pos,a in L[key].items():
    w[pos]-=x*a
    assert w[pos]>=0,(ab,key,pos,w[pos])
 if ab in L:take(ab)
 elif ab==B(2):
  take(R(2),Q(3,4))
  for j in I:
   if j!=2:take(M(j),r/(4*m))
 elif ab[0] in K.values() and ab[1] in I:
  i=next(i for i in I if K[i]==ab[0]);assert ab[1]!=i
  take(R(i))
 for i,index in zip(I,(119,129,132,141)):
  if ab==(index,i):take(('d',i),Q(4,9))
  if ab==(132+2*i,i):take(('d',i),Q(8,9))
 t=w[0,U[1]]-w[2,U[0]]
 if t>=0:take('T',Q(3,2)*t)
 else:take('C',-t)
 for j in I:take(('h',j),w[0,U[j]])
 take('S',w[-1,A])
 for c,v in list(w):
  if c==-1 and v!=A:take(('skip',v),w[c,v])
 for v in X:
  if len(set(v))>=3:take(('prep',v),w[-2,v])
 assert not any(w.values()),(ab,{k:x for k,x in w.items() if x})
 assert size(row)==sum(x*size(L[j]) for j,x in route.items())
 return route
def build():
 doc,rows,p,q=get()
 L=all_labels(rows)
 routes={ab:factor(ab,t,L) for ab,t in sorted(rows.items())}
 assert set(L)==set().union(*(set(v) for v in routes.values()))
 used_pure=set().union(*(set(routes[ab]) for ab,t in rows.items() if pure(t)))
 assert len(used_pure)==160
 print('PASS all branch coordinates S,P,F, 160 pure + 19 special + 4 diagonal + 7 other')
 print('pure branches',sum(map(pure,rows.values())),'distinct responses',len({json.dumps(terminal(t),sort_keys=True) for t in L.values()}))
 doc['layers'][2]=[terminal(t) for t in L.values()]
 ix={j:k for k,j in enumerate(L)}
 def tr(i,b):
  return {str(ix[j]):str(x*size(L[j])/56) for j,x in routes.get((i,b),{}).items()}
 for i,r0 in enumerate(doc['layers'][1]):
  r0['next_skip']=tr(i,-1)
  r0['next_read']=[tr(i,b) for b in A]
 return doc,p,q
def main():
 doc,p,q=build()
 valid=runpy.run_path(str(H/'constrained'/'section.py'))
 buf=valid['normalize'](doc)
 valid['verify'](buf,p,q,190)
 dst=here/'machine190.json'
 if sys.argv[1:]==['--write']:
  with dst.open('xb') as f:f.write(buf)
 else:assert not sys.argv[1:]
 assert dst.read_bytes()==buf
 print(sha256(buf).hexdigest(),'machine190.json')
if __name__=='__main__':main()
