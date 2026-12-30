"""A rational family on 10 <= D <= 61/6. No optimizer. Input files are anchor.json.gz and end.json.gz."""
from pathlib import Path
import gzip,json,os,sys
from fractions import Fraction as Q
from collections import Counter
wd=Path(__file__).resolve().parent
assert __debug__
W,N,H=Q(2339,288),Q(1525,288),Q(161,12)
def load(tag):
 def distinct(pairs):
  assert len(pairs)==len(dict(pairs))
  return dict(pairs)
 return json.loads(gzip.decompress((wd/(tag+'.json.gz')).read_bytes()),object_pairs_hook=distinct)
def parameters(D):
 D=Q(D)
 assert 10<=D<=Q(61,6)
 a=5*D/2-12
 t=Q(1,12)
 z=Q(5,2)-24/D
 w=(Q(3,2)-t/2+z)*D/2
 n=(1+t/2)*D/2
 assert w+n==a and w<=W and n<=N and Q(13)<=a<=H
 frac=(z-Q(1,10))/(Q(17,122)-Q(1,10))
 assert 0<=frac<=1
 return a,t,z,w,n,frac
def laws(r):
 yield -1,r['skip']
 yield from enumerate(r['read'])
def mass(v):return {170:Q(12),175:v[3],186:v[4],180:v[0],185:v[0],172:Q(75,2)-v[0],177:Q(75,2)-v[0],182:Q(75,2)-v[0]}
def build(D):
 a,t,z,w,n,frac=v=parameters(D)
 lo=load('anchor')
 hi=load('end')
 assert lo[0]['layers'][:2]==hi[0]['layers'][:2]
 m=mass(parameters(Q(61,6)))
 law=Counter()
 for (doc,axis),val in zip((lo,hi),(1-frac,frac)):
  for l,r in enumerate(doc['layers'][2]):
   alpha=m.get(l,1)*val
   for c,x in laws(r):
    for y,k in x.items():law[l,c,int(y),0]+=alpha*Q(k)
  for _,l,c,y,*vec in axis:
   for j,k in enumerate(vec,1):law[l,c,y,j]+=m.get(l,1)*val*Q(k)
 mids=doc['layers'][1]
 def transfer(l,E,k,cells,unit,delta):
  assert delta>=0
  if not delta:return
  def alter(r,x,y,v):
   xx,yy=str(x),str(y)
   rx=Q(r[xx])-v
   assert rx>0
   r[xx]=str(rx)
   r[yy]=str(Q(r.get(yy,0))+v)
  m[l]-=delta
  m[E]+=delta
  alter(mids[k]['next_read'][0],l,E,2*delta/123)
  for c in cells:
   r=mids[k+1]
   alter(r['next_skip']if c<0 else r['next_read'][c],l,unit,delta/69)
  for c,out in laws(doc['layers'][2][unit]):
   for y,x in out.items():
    assert x=='1'
    law[l,c,int(y),0]-=delta
    law[E,c,int(y),0]+=delta
 transfer(175,172,33,(1,3,4),137,W-w)
 transfer(186,172,33,(-1,),137,N-n)
 transfer(180,177,26,(1,2,4),21,H-a)
 transfer(185,182,20,(1,2,3),20,H-a)
 assert m==mass(v)
 for row in doc['layers'][2]:
  for c,o in laws(row):o.clear()
 axes=[]
 for l,c,y in sorted({(l,c,y)for l,c,y,_ in law}):
  v0,*vec=[Q(law[l,c,y,i],m.get(l,1)) for i in range(9)]
  assert v0+min(vec[:4])+min(vec[4:])>=0
  r=doc['layers'][2][l]
  if v0:(r['skip']if c==-1 else r['read'][c])[str(y)]=str(v0)
  if any(vec):axes.append([1,l,c,y,*map(str,vec)])
 return doc,axes
if __name__=='__main__':print(json.dumps(build(Q(sys.argv[1])),sort_keys=True,separators=(',',':')))
