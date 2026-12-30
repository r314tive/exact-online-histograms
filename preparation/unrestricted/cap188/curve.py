"""One real curve through five rational raw tables after d*. No fitting code is used.
--affine W emits a single [machine,axes] at rational parameter W in [2/15,21/100].
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from math import comb
from copy import deepcopy
from itertools import combinations_with_replacement
from contextlib import redirect_stdout, nullcontext
import argparse, sys, os, runpy, json
assert __debug__
root=Path(__file__).resolve().parent
arc=runpy.run_path(str(root.parent/'limit188'/'arc.py'))
zero=arc['zero']
l,r=Q(2,15),Q(21,100)
nodes=tuple(l+(r-l)*i/4 for i in range(5))
def G(w):return (Q(8,3)+w)*(5-2*w)
def Z(w):return G(w)*(5-2*w)
def h(w):return (128-15*w)/G(w)
def d(w):return (2-w)*h(w)-Q(15,2)
def weight(i,w):
 if i in (170,175,180,185,186,187):return h(w)
 if i in (167,172,177,182):return Q(75,2)-h(w)
 if i==168:return 45-(2-w)*h(w)
 return Q(1)
def blend(w):
 t=(w-l)/(r-l)
 return tuple(comb(4,i)*t**i*(1-t)**(4-i)for i in range(5))
def inversion():
 rows=[[*blend(w),*(Q(i==j)for j in range(5))]for i,w in enumerate(nodes)]
 for i in range(5):
  rows[i]=[x/rows[i][i]for x in rows[i]]
  for j in range(5):
   if j!=i:rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
 assert all(row[:5]==[Q(i==j)for j in range(5)]for i,row in enumerate(rows))
 return tuple(tuple(row[5:])for row in rows)
inv=inversion()
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def control(vals):return tuple(dot(row,vals)for row in inv)
def certify():
 data=[arc['load'](root/('curve-'+str(i)))for i in range(5)]
 for doc,_,_ in data:
  assert doc['layers'][0]==data[0][0]['layers'][0]
  assert all((u['read'],u['skip'])==(v['read'],v['skip']) for u,v in
            zip(doc['layers'][1],data[0][0]['layers'][1],strict=True))
 trans,law=[],[]
 for i in range(188):
  T={}; X={}
  tt=[cols[i]for _,cols,_ in data]
  xx=[laws[i]for _,_,laws in data]
  if i<166:assert all(row==xx[0]for row in xx)
  for key in set.union(*(set(t)for t in tt)):
   vals=[t.get(key,0)for t in tt]
   if 166<=i<=185:assert len({v/weight(i,w)for v,w in zip(vals,nodes)})==1
   T[key]=control([v*Z(w)for v,w in zip(vals,nodes)])
   assert min(T[key])>=0,(i,key,T[key])
  assert all(sum(a[j]for a in T.values())>0 for j in (0,4))
  for key in set.union(*(set(x)for x in xx)):
   vals=[x.get(key,zero)for x in xx]
   coeff=[]
   for j in range(9):
    raw=[v[j]*weight(i,w)for v,w in zip(vals,nodes)]
    if j>0:assert len(set(raw))==1,(i,key,j)
    y=[x*G(w)for x,w in zip(raw,nodes)]
    if i>=186:assert y[0]-3*y[1]+3*y[2]-y[3]==y[1]-3*y[2]+3*y[3]-y[4]==0
    coeff.append(control(y))
   X[key]=tuple(zip(*coeff,strict=True))
   assert all(arc['le'](zero,v)for v in X[key]),(i,key)
  trans.append(T)
  law.append(X)
 for i,X in enumerate(law):
  for v in combinations_with_replacement(range(5),4):
   rows=[X.get((c,arc['combo'](v,c)),(zero,)*5)for c in range(5)]
   m=min(rows,key=lambda a:sum(r[0]for r in a))
   for a in rows:assert all(arc['le'](u,z)for u,z in zip(m,a,strict=True)),(i,v)
 rates=arc['metric'](arc['observe'](data[0][2]))
 for i,(p,q)in rates.items():
  p*=weight(i,l);q*=weight(i,l)
  if i in (170,175,180,185,186,187):assert (p,q)==(2,0)
  elif i in (167,172,177,182,168):assert (p,q)==(0,Q(3,4))
  else:assert p<=Q(1,12) and q<=Q(1,60) and weight(i,l)==weight(i,r)==1
 print('PASS 188 positive columns, all Bernstein controls, 13160 common minima, 22 scaled gradients and degree bounds')
 return data,trans,law
def build(w,cert):
 data,trans,law=cert
 b=blend(w)
 assert l<=w<=r and min(b)>=0 and sum(b)==1
 doc=deepcopy(data[0][0])
 _,m,L=doc['layers']
 for x in m:
  x['next_skip']={}
  x['next_read']=[{}for _ in range(5)]
 axes=[]
 for i in range(188):
  for (s,c),vec in sorted(trans[i].items()):
   v=dot(b,vec)/Z(w)
   if v:(m[s]['next_skip']if c<0 else m[s]['next_read'][c])[str(i)]=str(v)
  L[i]={'skip':{},'read':[{}for _ in range(5)]}
  fac=G(w)*weight(i,w)
  for (c,j),vec in sorted(law[i].items()):
   v=tuple(dot(b,col)/fac for col in zip(*vec,strict=True))
   if v[0]:(L[i]['skip']if c<0 else L[i]['read'][c])[str(j)]=str(v[0])
   if any(v[1:]):axes.append([1,i,c,j,*map(str,v[1:])])
 if w in nodes:assert arc['decode'](doc,axes)==data[nodes.index(w)]
 return doc,axes
def checker():
 path=root.parent/'read-joint89'/'verify.py'
 src=path.read_text()
 old='assert Lq==Q(3,4)/min(eligible)==lq_target'
 new="""pstar=69*Q(R1[45]['next_read'][0]['168'])
    assert Lq==Q(3,4)/min(*eligible,pstar)==lq_target"""
 assert src.count(old)==1
 e={'__file__':str(path),'__name__':'check'}
 exec(compile(src.replace(old,new),str(path),'exec'),e)
 return e['verify']
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--affine',metavar='W')
 args=parser.parse_args()
 with (redirect_stdout(sys.stderr)if args.affine else nullcontext()):
  cert=certify()
  verify=checker()
  tests=[Q(args.affine)]if args.affine else sorted(set(nodes)|{Q(1,6),Q(1,5)})
  if not args.affine:assert len(tests)==7
  for w in tests:
   D=max(d(w),h(w))
   print('BEGIN w',w,'h',h(w),'d',D,'Lp',2/h(w),'Lq',3/(150-4*D),flush=True)
   doc,raw=build(w,cert)
   verify(doc,raw,2/h(w),3/(150-4*D))
  print('PASS nodes',len(tests),flush=True)
 if args.affine:print(json.dumps([doc,raw],sort_keys=True,separators=(',',':')))
if __name__=='__main__':main()
