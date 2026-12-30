"""G2 transfer on width 188. Run from this directory with nice -n 15 python3 -IBS gfold.py."""
from fractions import Fraction as Q
import itertools as it, hashlib, platform, os, sys, runpy
from collections import Counter
from pathlib import Path
assert os.nice(0)>=15 and __debug__ and sys.flags.isolated
U=Path(__file__).resolve().parent.parent
M=runpy.run_path(str(U/'ref-move/construct.py'))
base,change,add,key,Y,S,T,Es=map(M.get,('base','change','add','key','Y','S','T','E'))
I=range(1,5); P=[tuple(Q(i==j) for j in I)for i in I]
def pars(r):
 r=Q(r);assert r==12
 h=(18-r)/4
 C,L=Q(60),60-h
 J=C+L+r
 w=290-5*h
 assert w==128+J+24
 return h,C,L,J,w
def assign(q,r,t,a,b):
 h,C,L,J,w=pars(r)
 assert 0<=t<=1 and 0<=a<=C+12*q[0] and 0<=b<=L+12*q[3] and a+b<=J
 u={(2,1):a,(2,4):b,(2,3):(54+3*h)*(1-t)}
 s={(2,1):108-3*h-(108-3*h-J/2)*t-(a+b)/2,
    (2,3):108-(26-h/2+r/2)*t-(a+b)/2,(2,4):108*t}
 for i,B in ((1,-22),(3,0),(4,22)):
  u[i,2]=28+8*q[1]+B*t
  s[i,2]=108-s[2,i]
  for j in (1,3,4):
   if j!=i:u[i,j]=42+12*q[j-1]-u[2,j]/2
 s[1,3]=Q()
 s[1,4]=182-s[1,2]-sum(u[1,j]for j in I if j!=1)
 s[3,4]=288-s[3,2]-sum(u[3,j]for j in I if j!=3)-108
 for (i,j),v in tuple(s.items()):s.setdefault((j,i),108-v)
 for i,A in enumerate([182,270,288,288],1):
  vv=20*t if i==2 else 20*(1-t) if i==4 else Q()
  assert sum(u[i,j]+s[i,j]for j in I if j!=i)+vv==A,(i,q,r,t,a,b,u,s)
  assert sum(u[j,i]for j in I if j!=i)==84+24*q[i-1]
  for j in I:
   if j!=i:
    assert 0<=s[i,j]<=108,('S',i,j,s[i,j],q,r,t,a,b)
    assert 0<=u[i,j]<=60+12*q[j-1],('T',i,j,u[i,j],q,r,t,a,b)
 assert 0<=u[2,3]<=60+12*q[2]-h and 0<=s[2,1]<=108-3*h
 return u,s
def build(p,q,r,t,a,b,z,x=Q(),y=Q(),flip=None):
 r,t,a,b,z,x,y=map(Q,(r,t,a,b,z,x,y))
 assert abs(z)<=6*(q[0]+q[1]) and max(abs(x),abs(y))<=1
 h,C,L,J,w=pars(r)
 u,s=assign(q,r,t,a,b)
 doc=base(188,p,q)
 _,rows,f=doc['layers']
 for i,j,e in ((3,4,1),(4,3,-1)):
  u[i,1]+=e*(-1+x/20)
  u[i,2]+=e*y/20
  s[i,j]+=e*(1-(x+y)/20)
 for i,j in it.permutations(I,2):
  l=Es[i];m=212 if i==1 else 324
  ds=s[i,j]-m*Q(f[l]['skip'].get(key(S(i,j)),0))
  du=u[i,j]-27-3*q[i-1]-9*q[j-1]
  assert 0<=s[i,j]<=108 and 0<=u[i,j]<=60+12*q[j-1]
  for off,factor in ((0,Q(1,m)),(1,Q(-1,540))):
   change(f[l+off],S(i,j),ds*factor)
   change(f[l+off],T(j),du*factor)
   if i in (1,2) and j in (3,4):
    dz=z if (i,j) in ((1,3),(2,4)) else -z
    add(f[l+off]['read'][0],key(T(j),0),dz*factor)
 for i,sign in ((2,-1),(4,1)):
  l=Es[i];delta=20*(1-t)
  change(f[l],'0013',sign*delta/324)
  change(f[l+1],'0013',-sign*delta/540)
 if flip is not None:
  for j in (3,4):
   for i,plus,minus in ((2,7-j,1),(1,2,7-j),(j,1,2)):
    m=212 if i==1 else 324
    for off,factor in ((0,Q(1,m)),(1,Q(-1,540))):
     for v,sg in ((plus,1),(minus,-1)):
      val=6*sg*q[j-1]*(-1 if flip and j==4 else 1)
      add(f[Es[i]+off]['read'][0],key(T(v),0),val*factor)
 tr=rows[34]['next_read'][0]
 assert Q(tr['173'])==Q(15,23)
 for l,v in ((173,w),(23,18),(127,20),(128,116),(131,96),(13,5*h)):
  assert l==173 or str(l)not in tr
  tr[str(l)]=str(v/Q(828))
 law=f[173]
 for word,v in [('00134',18),('0013',20),('0014',116),('0034',96),('00034',3*h),('0003',h),('0004',h)]:
  change(law,word,-Q(v,540))
 for row in (law['skip'],*law['read']):
  for k,v in row.items():row[k]=str(Q(v)*540/w)
 return doc
def linear(p,q,x=Q(),y=Q(),scale=Q(1)):
 t=(1+scale*(q[0]-q[1]))/2
 h,C,L,J,w=pars(12)
 return build(p,q,12,t,C*t+12*q[0],L*t,6*(q[0]-q[1]),x,y)
def obs(l,c):
 z=Counter({Y[int(k)]:Q(v) for k,v in l['skip'].items()})
 z.update({Y[int(k)]:Q(v) for k,v in l['read'][c].items()})
 return z
def dist(v,t):
 z=v.copy();z.subtract(t)
 return sum(map(abs,z.values()),Q())/2
if __name__=='__main__':
 print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
 for p in (Path(__file__),U/'ref-move/construct.py',U/'ref-move/zero188.json.gz'):
  print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)
 for scale in [Q(1),Q(1,2)]:
  data=[linear(P[0],q,scale=scale)['layers'][2]for q in P]
  for i in [*range(167,169),*range(172,174),*range(177,179),*range(182,184)]:
   cols=[max(dist(obs(s[i],c),obs(t[i],c))for s,t in it.combinations(data,2))for c in range(5)]
   print('L',scale,i,*map(str,cols))
  for q,f in zip(P,data):print('G2',q,{k:str(v*pars(12)[-1])for k,v in obs(f[173],0).items()})
