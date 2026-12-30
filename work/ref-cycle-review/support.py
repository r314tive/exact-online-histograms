from pathlib import Path
from fractions import Fraction as Q
import hashlib,runpy,os,sys,platform,itertools as it
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
here=Path(__file__).parent
d=runpy.run_path(str(here/'family.py'))
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
for f in (Path(__file__),here/'family.py',here/'witness.py'):print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
for n in (189,188):
 Y,Es,I,P=(d[v]for v in ('Y','Es','I','P'))
 _,axes=d['mod']['seed'](n)
 for l,c,u,co in axes:
  if l in [Es[i]+off for i in I for off in (0,1)]and any(co[:4]):
   assert l==168
   obs=Y[int(u)] if c<0 else Y[int(u)].replace(str(c),'',1)
   assert not obs.startswith('000')
 print(n,'p does not affect the modified raw components')
 for r in (0,12):
  v,h,k,F,w=d['params'](n,r)
  C,L,J=d['abc'](n,r)
  assert Q(57)<=C<=60 and Q(109,2)<=L<=60
  for flip in (False,True):
   b0,b1=[d['build'](n,P[0],P[0],r,t,0,0,0,flip=flip)['layers'][2][172]for t in (0,1)]
   T=d['valmul'](d['delta'](d['obs'](b1,0),d['obs'](b0,0)),w)
   assert T=={'00013':F-C-L,'00003':2*h+5*k-34-v,'00014':J/2-108,'00034':3*h+J/2-108}
   assert min(map(abs,T.values()))>=33
   print(n,r,'flip',flip,'V',T)
assert (72*256*93*2*2-109*254*9*10)/Q(4*100*1000)<Q(11)
assert 144*Q(5,4)*17/278>11
print('PASS')
