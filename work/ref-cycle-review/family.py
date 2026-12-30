"""Partial cyclic transport, with separate variables for the two T preparations.
Run with nice -n 15 python3 -IBS family.py. No solver and no edits to parent sources.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,runpy,os,sys,platform,itertools as it
from collections import Counter
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
U=Path(__file__).resolve().parents[1]
src=U/'ref-139/source/construct.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='d52db45fb90a2da2be27025d46c71d7f6d67578bcb5f5d880d318478b879c941'
mod=runpy.run_path(str(src))
orig,params,Es,key,Y,S,change,add=[mod[k]for k in ('build','params','E','key','Y','S','change','add')]
I=range(1,5)
P=tuple(tuple(Q(k==i)for k in I)for i in I)
def abc(n,r):
 v,h,k,F,w=params(n,r)
 C,L=60-k,60-h
 return C,L,C+L+r
def build(n,p,q,r,t,a,b,z,x=Q(),y=Q(),flip=False):
 q=tuple(map(Q,q))
 r,t,a,b,z,x,y=map(Q,(r,t,a,b,z,x,y))
 C,L,J=abc(n,r)
 assert 0<=a<=C+12*q[0] and 0<=b<=L+12*q[3] and a+b<=J
 w=params(n,r)[-1]
 m=(0,212,w,324,324)
 doc=orig(n,p,q,r,t,0,z,x,y)
 # Variations of u21,u24,s21,s23 relative to construct.py with g=0
 A=a-C*t
 B=b-L*t
 f=(J*t-a-b)/2
 g=-f-A-B
 d={(2,'0001'):A,(2,'0004'):B,(2,S(2,1)):f,(2,S(2,3)):g,
    (1,'0004'):-B/2,(3,'0004'):-B/2,
    (3,'0001'):-A/2,(4,'0001'):-A/2,
    (1,S(1,2)):-f,(3,S(3,2)):-g,
    (1,S(1,4)):f+B/2,(4,S(4,1)):-f-B/2,
    (3,S(3,4)):g+(A+B)/2,(4,S(4,3)):-g-(A+B)/2}
 assert all(sum(x0 for (i,u),x0 in d.items()if i==j)==0 for j in I)
 assert all(sum(x0 for (i,u),x0 in d.items()if u==word)==0 for word in {u for i,u in d})
 layers=doc['layers'][2]
 for (i,word),val in d.items():
  for off in (0,1):
   factor=Q(-1,540)if off else Q(1,m[i])
   change(layers[Es[i]+off],word,val*factor)
 for j in (3,4):
  for i,plus,minus in ((2,7-j,1),(1,2,7-j),(j,1,2)):
   for off in (0,1):
    factor=Q(-1,540)if off else Q(1,m[i])
    for u,sign in ((plus,1),(minus,-1)):
     val=6*sign*q[j-1]*(-1 if flip and j==4 else 1)
     add(layers[Es[i]+off]['read'][0],key('000'+str(u),0),val*factor)
 return doc
def margins(n,pnt):
 q1,q2,q3,r,a,b=pnt
 q4=1-q1-q2-q3
 C,L,J=abc(n,r)
 return q1,q2,q3,q4,r,12-r,a,b,C+12*q1-a,L+12*q4-b,J-a-b
def vertices(n):
 o=[Q()]*6
 rhs=margins(n,o)
 cols=[margins(n,[Q(i==j)for j in range(6)])for i in range(6)]
 rows=[[c[k]-u for c in cols]+[-u]for k,u in enumerate(rhs)]
 pts=set()
 for active in it.combinations(rows,6):
  mat=list(active)
  for i in range(6):
   j=next((k for k in range(i,6)if mat[k][i]),None)
   if j is None:break
   mat[i],mat[j]=mat[j],mat[i]
   mat[i]=[x/mat[i][i]for x in mat[i]]
   for k in range(6):
    if i!=k and mat[k][i]:mat[k]=[x-mat[k][i]*y for x,y in zip(mat[k],mat[i])]
  else:
   x=tuple(row[-1]for row in mat)
   if 0<=x[3]<=12 and min(margins(n,x))>=0:pts.add(x)
 return sorted(pts)
def read(f,c):return Counter({Y[int(y)].replace(str(c),'',1):Q(v) for y,v in f['read'][c].items()})
def obs(f,c):
 a=Counter({Y[int(y)]:Q(v) for y,v in f['skip'].items()})
 for y,v in f['read'][c].items():a[Y[int(y)]]+=Q(v)
 return a
def delta(a,b):
 z=a.copy()
 z.subtract(b)
 return Counter({k:v for k,v in z.items()if v})
def valmul(z,w):return Counter({k:v*w for k,v in z.items()if v*w})
def tv(z):return sum(map(abs,z.values()),Q())/2
def check(n):
 pts=vertices(n)
 print('N',n,'vertices of the six-dimensional polytope',len(pts),'r values',sorted(set(p[3]for p in pts)),flush=True)
 assert all(r in (0,12) and (u,v,x,1-u-v-x) in P for u,v,x,r,a,b in pts)
 count=0
 for u,v,o,r,a,b in pts:
  q=(u,v,o,1-u-v-o)
  w=params(n,r)[-1]
  scale=(0,212,w,324,324)
  for t,z,x,y,flip in it.product((0,1),sorted({-6*(u+v),6*(u+v)}),(-1,1),(-1,1),(False,True)):
   f=build(n,P[0],q,r,t,a,b,z,x,y,flip)['layers'][2]
   count+=1
   for i,off in it.product(I,(0,1)):
    m=540 if off else scale[i]
    l=f[Es[i]+off]
    R=[read(l,c)for c in range(5)]
    assert all(min(d.values())>=0 for d in R)
    assert all(sum(obs(l,c).values())==1 for c in range(5))
    for j in I:
     if i==j:continue
     word='000'+str(j)
     pc=min(row[word]for row in R)
     assert all(pc==R[c][word]for c in (set(I)-{i,j} if off else {i}))
     if i==2 and not off:
      H=6*(u+v)+12*o+z+12*q[3]*flip
      d=12*q[3]*flip
      assert m*(R[0][word]-pc)=={1:d,3:12-H,4:H-d}[j]
 print('polytope vertices with t, z, x, y and both orientations',count,'PASS',flush=True)
 for r,flip in it.product((0,12),(False,True)):
  print('r, flip',r,flip)
  v,h,k,F,w=params(n,r)
  C,L,J=abc(n,r)
  a0=F-C-L
  assert a0>=128
  A=[build(n,P[0],q,r,t,a,b,z,flip=flip)['layers'][2]
     for (q,t,a,b,z)in [(p,0,0,0,0)for p in P]+[(P[0],1,0,0,0),(P[0],0,1,0,0),(P[0],0,0,1,0),(P[0],0,0,0,1)]]
  for i in I:
   for off in (0,1):
    l=Es[i]+off
    m=540 if off else (0,212,w,324,324)[i]
    size=[Q()]*5
    for c in range(5):
     rows=[obs(f[l],c)for f in A]
     axes=[valmul(delta(y0,rows[0]),m)for y0 in rows[4:]]
     mx=max(m*tv(delta(x0,y0))for x0,y0 in it.combinations(rows[:4],2))
     size=[max(x0,y0)for x0,y0 in zip(size,[mx,*map(tv,axes)])]
     if i==2 and not off and c==0:
      T,M,N,Z=axes
      assert list(map(tv,axes))==[a0,1,1,1]
      assert Z==Counter({'00004':Q(1),'00003':-Q(1)})
      assert M==Counter({'00001':Q(1),'00034':Q(-1,2),'00014':Q(-1,2)})
      assert N==Counter({'00004':Q(1),'00034':Q(-1,2),'00014':Q(-1,2)})
      assert all(min(col)>=0 or max(col)<=0 for col in ([z0[u]for z0 in axes] for u in set().union(*axes)))
    if not off:print(l,*map(str,size))
    W,T,M,N,Z=size
    if i==2:assert T==a0 and M==N==Z==1 and W==12
    if l!=172:
     bound=(Q(7,270)if l==168 else Q())+Q(1,500)+(5*W/24+T+72*(M+N)+12*Z)/m
     assert bound<Q(17,20),(bound,l,r)
 print('axes and secondary bounds PASS',n,flush=True)
if __name__=='__main__':
 print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0), flush=True)
 print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
 for n in (189,188):check(n)
