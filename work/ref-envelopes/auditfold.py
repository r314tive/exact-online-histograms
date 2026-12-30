"""Audit actual G2 moves. Base verifier borrowed from ref-move-review. Independent follow-up assertions."""
from pathlib import Path
import runpy, os, sys, platform, hashlib,json
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
assert os.nice(0)>=15 and sys.flags.isolated and __debug__
pwd=Path(__file__).resolve().parent
U=pwd.parent
M=runpy.run_path(str(pwd/'gfold.py'))
R=runpy.run_path(str(U/'ref-move-review/replay.py'))
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
for p in (Path(__file__),pwd/'gfold.py',U/'ref-move-review/replay.py',U/'ref-move/zero188.json.gz',U/'ref-move/construct.py',U.parent/'exact/data/machine179.json',U/'ref-move-review/REPORT.ru.md',U/'ref-cycle-review/REPORT.ru.md',U/'ref-289/RESULT.ru.md',U/'ref-upper-degree/RESULT.ru.md'):
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)
R['base'].__globals__['machine']=json.loads((U.parent/'exact/data/machine179.json').read_bytes())
doc,allsets,paths=R['base'](188)
e,labs,combine,advance,precheck,observed,unpack,decorated,slope,tv=map(R.get,('e','labs','combine','advance','precheck','observed','unpack','decorated','slope','tv'))
build,linear,pars=map(M.get,('build','linear','pars'))
h,C,L,J,w=pars(12)
roots=linear(e[0],e[0])['layers'][:2]
assert roots[0]==doc['layers'][0]
precheck(roots[1],188)
split={173:w/540,23:Q(18,540),127:Q(20,540),128:Q(116,540),131:Q(96,540),13:Q(5*h,540)}
assert sum(split.values())==1
nm=0
for m,b,mu in paths:
 nu=advance(roots[1],m,b)
 for i in nu.keys()|mu.keys()|split.keys():
  assert nu.get(i,0)==(mu.get(i,0)if i!=173 else 0)+mu.get(173,0)*split.get(i,0)
 assert len({mu.get(l,0)/Q(d)-mu.get(l+1,0)/Q(540)for l,d in zip(labs[::2],[212,324,324,324])})==1
 nm+=int(bool(mu.get(173)))
print('PASS all 3150 actual arrivals, 173 reached on',nm,'weights',split,flush=True)
changedids=tuple(set(labs)|set(split))
common={}; cornercnt=0
for j,q in enumerate(e):
 for i,t,a,b,z,x,y,flip in product(range(4),(0,1),(Q(0),C+12*q[0]),(Q(0),L+12*q[3]),sorted(set((-6*(q[0]+q[1]),6*(q[0]+q[1])))),(-1,1),(-1,1),(None,False,True)):
  mach=build(e[i],q,12,t,a,b,z,x,y,flip)
  assert mach['layers'][:2]==roots
  before=allsets[i,j]
  f=mach['layers'][2]
  changed={l:decorated(unpack(f[l]),common,l)for l in changedids}
  for l in split:
   if l!=173:assert changed[l]==before[l]
  rawall=combine(changed,split)
  assert decorated({key:val for key,val in rawall.items()if key[0]!=-2 and val})=={key:val for key,val in rawall.items()if val}
  changed[173]=rawall
  dif=[]
  for l in labs:
   old=before[l];new=changed[l]
   dif.append({k:new.get(k,0)-old.get(k,0)for k in new.keys()|old.keys()if new.get(k,0)!=old.get(k,0)})
  for d,l,r in zip((212,324,324,324),dif[::2],dif[1::2]):
   assert {k:-v*d/540 for k,v in l.items()}==r
  assert not any(combine(dif,{0:212,2:324,4:324,6:324}).values())
  cornercnt+=1
print('PASS',cornercnt,'corners jointly, common minimizing inputs for each label and old part incl overlays, read/skip/minimum cancellation',flush=True)
for scale in (Q(1,2),Q(1),Q(9999,10000)):
 table={}
 for i,p in enumerate(e):
  for j,q in enumerate(e):
   f=linear(p,q,scale=scale)['layers'][2]
   table[i,j]=[observed(unpack(l))for l in f]
   for l,row in enumerate(f):
    if l not in labs:assert decorated(unpack(row))==allsets[i,j][l]
   # Directly compare complete observed and minimum-weighted laws on affected histories.
   vals={l:decorated(unpack(f[l]))for l in changedids}
   for m,k,mu in paths:
    if not set(mu)&set(labs):continue
    nu=advance(roots[1],m,k)
    def take(z):return {l:z[l]for l in changedids if l in z}
    assert combine(vals,take(nu))==combine(allsets[i,j],take(mu))
 sp=[max(slope(table[i,k][l],table[j,k][l])for i,j in combinations(range(4),2)for k in range(4))for l in range(188)]
 sq=[max(slope(table[k,i][l],table[k,j][l])for i,j in combinations(range(4),2)for k in range(4))for l in range(188)]
 u={l for l,x in enumerate(sp) if x};v={l for l,x in enumerate(sq) if x}
 assert len(u)==14 and len(v)==8 and len(u|v)==21
 assert max(sp)==sp[170]==Q(1,7) and sp[173]==0
 expected=(Q(493,2)*scale+24)/w
 assert max(sq)==sq[173]==tv(table[0,0][173][0],table[0,1][173][0])==expected
 assert all(sp[l]+sq[l]+Q(1,500)<expected for l in range(188)if l!=173)
 if scale==1:assert expected==Q(541,565)>Q(539,563)
 print('PASS D=1 scale',scale,'all p,q vertices, 188 labels, stopping constraints via actual laws, Lp,Lq,L',max(sp),max(sq),expected,'prices 14/21')
for flip in (False,True):
 def point(j,t=0,a=0,b=0,z=0):return build(e[0],e[j],12,t,a,b,z,flip=flip)['layers'][2]
 rows=[point(j)for j in range(4)]+[point(0,1),point(0,a=1),point(0,b=1),point(0,z=1)]
 for l,m in zip(labs,[212,540,324,w,324,540,324,540]):
  vectors=[observed(unpack(f[l]))for f in rows]
  norms=[m*max(slope(y,z)for y,z in combinations(vectors[:4],2))]+[m*slope(y,vectors[0])for y in vectors[4:]]
  if l in [173,172]:
   assert norms==[12,128,1,1,1]
   if l==173:
    for x in vectors[4:]:
     print('173 flip',flip,'axis',{''.join(map(str,R['Y'][k])):str(m*(x[0].get(k,0)-vectors[0][0].get(k,0)))for k in x[0].keys()|vectors[0][0].keys()if x[0].get(k)!=vectors[0][0].get(k)})
  if l not in (172,173):
   W,T,A,B,Z=norms
   lim=(Q(7,270)if l==168 else 0)+Q(1,500)+(Q(5,24)*W+T+72*(A+B)+12*Z)/m
   assert lim<Q(17,20),(l,lim)
  print('axes',l,flip,*map(str,norms))
print('PASS')
