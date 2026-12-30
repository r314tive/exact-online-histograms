"""Read the two actual machines. Check all interpolation and transfer premises by rational arithmetic."""
from pathlib import Path
import runpy,os,sys,platform
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
wd=Path(__file__).resolve().parent
assert __debug__
cfg=runpy.run_path(str(wd/'family.py'))
check=runpy.run_path(str(wd/'replay19.py'))['check']
A=tuple(range(5))
Y=list(combinations_with_replacement(A,5));index={y:i for i,y in enumerate(Y)}
V=list(combinations_with_replacement(A,4))
def cell(v,c):return index[tuple(sorted(v+(c,)))]
Z=(Q(0),)*8
W=Q(2339,288);N=Q(1525,288);H=Q(161,12);T=Q(1,12)
def premises():
 inputs=[cfg['load'](tag) for tag in ('anchor','end')]
 assert inputs[0][0]['layers'][:2]==inputs[1][0]['layers'][:2]
 corners={}
 for i,(doc,axes) in enumerate(inputs):
  check((doc,axes),Q(12),H,T,[Q(1,10),Q(17,122)][i],W,N)
  p={(l,c,y):tuple(map(Q,vec)) for _,l,c,y,*vec in axes}
  assert len(p)==len(axes)
  for l,r in enumerate(doc['layers'][2]):
   for c,out in cfg['laws'](r):
    for y,k in out.items():
     vals=p.get((l,c,int(y)),Z)
     corners[i,l,c,int(y)]=tuple(Q(k)+vals[b]+vals[h]for b,h in product(range(4),range(4,8)))
 def all32(l,c,y):return sum((corners.get((i,l,c,y),(0,)*16)for i in range(2)),())
 for l in range(189):
  for v in V:
   reads=[all32(l,c,cell(v,c))for c in A]
   assert tuple(map(min,zip(*reads)))in reads
  for y in range(len(Y)):assert (0,)*32 in [all32(l,c,y)for c in A]
 print('PASS 2 x 16 corners common read minimum per old part, skip minimum per output')
 for l,v in [(137,(0,1,3,4)),(20,(0,0,1,2,3)),(21,(0,0,1,2,4))]:
  if l==137:assert all(all32(l,c,cell(v,c))==(1,)*32 for c in A)
  else:assert all32(l,-1,index[v])==(1,)*32
 for l,m,d in [(175,W,Q(923,288)),(186,N,Q(925,288))]:
  pre=[all32(l,c,cell((0,1,3,4),c))for c in A]
  assert tuple(map(min,zip(*pre)))==(d/m,)*32
 for l,u in [(180,21),(185,20)]:assert all32(l,-1,u)==(Q(61,24)/H,)*32
 print('PASS stationary unit laws, weighted reserves 923/288, 925/288, 61/24, 61/24')
 for l in (172,175,186):
  assert any(c!=2 and all32(l,c,index[A])==(0,)*32 for c in A)
 print('PASS skip witnesses survive adding U2')
 ax=[{(l,c,y):tuple(map(Q,vec)) for _,l,c,y,*vec in axes} for doc,axes in inputs]
 pm={166,169,170,171,173,174,175,176,179,180,181,184,185,186}
 qm={167,168,172,173,177,178,182,183}
 for l in range(189):
  hits={y for a in ax for j,c,y in a if l==j}
  def obs(a,c,y,h):return a.get((l,-1,y),Z)[h]+a.get((l,c,y),Z)[h]
  for offset,movers in [(0,pm),(4,qm)]:
   coords=[tuple(obs(a,c,y,h) for a in ax) for c,y,h in product(A,hits,range(offset,offset+4))]
   if l in movers:assert any(x*y>0 for x,y in coords)
   else:assert not any(x or y for x,y in coords)
   if offset:assert all(x==y for x,y in coords)
  if l==186:
   assert all(N*(obs(a,2,21,0)-obs(a,2,21,2))==1+T/2 for a in ax)
 print('PASS all observable sign witnesses, fixed q directions, label 186 at input 2 from vertex 3 to 1')
def audit():
 print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
 premises()
 for D in [Q(10),Q(121,12),Q(61,6)]:
  doc,axes=cfg['build'](D)
  a,t,z,w,n,_=cfg['parameters'](D)
  if D==Q(61,6):assert [doc,axes]==cfg['load']('end')
  check((doc,axes),Q(12),a,t,z,w,n)
 print('PASS two anchors and three rational members')
if __name__=='__main__':audit()
