"""Independent exact check of the update only. Use original maps as inputs, not verifiers."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, runpy, os, sys, platform, itertools as it
from collections import Counter
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
U=Path(__file__).resolve().parents[1]
A=U/'ref-139'
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0), flush=True)
for f in [Path(__file__), A/'RESULT.ru.md', A/'cycle.py',A/'decompose.py',*sorted((A/'source').iterdir())]:
 print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
d=runpy.run_path(str(A/'cycle.py'))
build=d['amended']
orig=d['orig_build']
params=d['params']
Y=[''.join(t) for t in it.combinations_with_replacement("01234",5)]
P=tuple(tuple(Q(k==i)for k in range(4))for i in range(4))
Es=(0,167,172,177,182)
labels=tuple(x+u for x in Es[1:]for u in (0,1))
I=range(1,5)
def branch(layer,a,x):
 b=Counter()
 for i,c in a.items():
  for r in (layer[i]['next_read'][x],layer[i]['next_skip']):
   for k,v in r.items():b[int(k)]+=Q(v)*c
 assert sum(b.values())==1 and min(b.values())>0
 return b
def readold(f,c):
 return Counter({Y[int(y)].replace(str(c),'',1):Q(v) for y,v in f['read'][c].items()})
def obs(f,c):
 a=Counter({Y[int(y)]:Q(v) for y,v in f['skip'].items()})
 for y,v in f['read'][c].items():a[Y[int(y)]]+=Q(v)
 return a
def delta(a,b):
 z=a.copy()
 z.subtract(b)
 return Counter({k:v for k,v in z.items()if v})
def valmul(z,w):return Counter({k:v*w for k,v in z.items()if v*w})
def tv(z):return sum(map(abs,z.values()))/2
def check(n,r):
 _,h,k,F,w=params(n,r)
 m={i:b for i,b in enumerate((0,212,w,324,324))}
 W={Es[i]+j:(540 if j else m[i]) for i in I for j in (0,1)}
 L=orig(n,P[0],P[0],r,0,0,0)['layers'][:2]
 states=set()
 histories=0
 for a,c,e in it.product(range(126),range(5),range(5)):
  z=branch(L[1],branch(L[0],{a:Q(1)},c),e)
  if z.keys()&W.keys():
   histories+=1
   u=tuple(z[l]/W[l] for l in labels)
   states.add(u)
   assert len({u[2*i]-u[2*i+1]for i in range(4)})==1
 print('N,r',n,r, '3150 histories checked, affected, unique projections',histories,len(states), flush=True)
 minima={}
 samples={}
 total=0
 for pi,qi,t in it.product(range(4),range(4),(0,1)):
  p,q=P[pi],P[qi]
  for z,g in it.product(sorted({6*(q[0]+q[1]),-6*(q[0]+q[1]),Q()}),sorted({Q(),r*q[0]})):
   for x,y in [(0,0),*it.product((-1,1),repeat=2)]:
    J=n,p,q,r,t,g,z,x,y
    old=orig(*J)['layers']
    new=build(*J)['layers']
    assert old[:2]==L==new[:2]
    assert all(f==f0 or (l in labels and f['skip']==f0['skip']and f['read'][1:]==f0['read'][1:]) for l,(f,f0)in enumerate(zip(new[2],old[2],strict=True)))
    shifted={}
    data={}
    for i,c in it.product(I,(0,1)):
     l=Es[i]+c
     f=new[2][l]
     a=[readold(f,j)for j in range(5)]
     b=readold(old[2][l],0)
     for j in range(5):
      assert min(a[j].values())>=0 and all(len(k)==4 for k in a[j])
      data[l,j]=obs(f,j)
      assert sum(data[l,j].values())==1 and min(data[l,j].values())>=0
     for u in set().union(*a,b):
      v=min(row[u]for row in a)
      assert v==min(b[u],*(row[u]for row in a[1:]))
      minima.setdefault((l,u),set(range(5))).intersection_update(j for j in range(5)if a[j][u]==v)
      assert minima[l,u],(l,u)
     if l==172:
      H=6*(q[0]+q[1])+12*q[2]+z
      assert [w*(a[0][u]-min(row[u]for row in a))for u in ('0001','0003','0004')]==[0,12-H,H]
     shifted[l]=valmul(delta(a[0],b),W[l])
     expect=Counter()
     for j in (3,4):
      tab={1:(2,7-j),2:(7-j,1),j:(1,2)}
      if i in tab:
       for sign,u in zip((1,-1),tab[i]):
        expect['000'+str(u)]+=6*sign*(-1)**c*q[j-1]
     assert shifted[l]==expect
    assert all(sum(shifted[l][u] for l in Es[1:])==0 for u in set().union(*shifted.values()))
    total+=1
    if not x and not y:
     samples[pi,qi,t,g,z]=data
    else:
     ref=samples[pi,qi,t,g,z]
     for (l,j),v in data.items():
      ch=delta(v,ref[l,j])
      if l not in (177,178,182,183):assert not ch
      else:
       assert tv(ch)<=Q(1,3240)
       if j==0:
        sgn=1 if l in (177,183)else -1
        assert ch==valmul(Counter({'00001':x,'00002':y,'00012':-x-y}),Q(sgn,20*W[l]))
 for (l,u),j in minima.items():
  if u in ('0001','0002','0003','0004'):
   i=next(i for i in I if l-Es[i]in(0,1))
   assert ({i} if l==Es[i] else set(I)-{i,int(u[-1])})<=j
 print('all corners plus auxiliary centres, fixed minima',total,len(minima),flush=True)
 for l in labels:
  ref=lambda j,t=0,g=0,z=0,c=0:samples[0,j,t,g,z][l,c]
  sup=[Q()]*4
  for c in range(5):
   basis=[valmul(delta(ref(u,c=c),ref(v,c=c)),W[l])for u,v in it.permutations(range(4),2)]
   T=valmul(delta(ref(0,1,c=c),ref(0,c=c)),W[l])
   G=valmul(delta(ref(0,0,r,c=c),ref(0,c=c)),Q(W[l],r or 1))
   Z=valmul(delta(ref(0,0,0,6,c),ref(0,c=c)),Q(W[l],6))
   sup=[max(u,v)for u,v in zip(sup,(max(map(tv,basis)),tv(T),tv(G),tv(Z)))]
   if l==172 and c==0:
    assert Z==Counter({'00004':Q(1),'00003':-Q(1)})
    assert all(T[u]*G[u]>=0 and T[u]*Z[u]>=0 and G[u]*Z[u]>=0 for u in T.keys()|G.keys()|Z.keys())
    assert tv(T)==F and tv(G)==bool(r)
   for (pi,qi,t,g,z),data in samples.items():
    expected=valmul(delta(ref(qi,c=c),ref(3,c=c)),W[l])
    if l==172 and c==0:assert expected==valmul(Z,[6,6,12,0][qi])
    if l!=168:assert data[l,c]==samples[0,qi,t,g,z][l,c]
    for v,a in ((T,t),(G,g),(Z,z)):expected.update(valmul(v,a))
    assert expected==valmul(delta(data[l,c],samples[pi,3,0,0,0][l,c]),W[l])
  print(l,*(str(v)for v in sup))
  C,F0,G0,Z0=sup
  if l==172:continue
  pl=Q(7,270)if l==168 else 0
  assert pl+Q(1,500)+(5*C/24+F0+15*G0+12*Z0)/W[l]<Q(4,5)*F/w
  if r:
   assert F0*w<F*W[l]
   assert pl+Q(1,500)+(C+F0*(w/3-24)/F+12*G0+12*Z0)/W[l]<Q(1,3)
 print('OK',n,r,flush=True)
for n in (189,188):
 for r in (12,0):check(n,r)
