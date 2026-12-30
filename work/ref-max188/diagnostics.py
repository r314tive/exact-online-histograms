from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('seekdrop.py'))).items()if not k.startswith('__')})
c0=capture()
for l in (153,154,158,159,160,161,162,163,164,165):
 print('label',l,'initial')
 f=c0['f'][l]
 for k0 in sorted(f):print(k0,f[k0])
 if 162<=l<=165:
  print('actual')
  for i,key in enumerate(c0['names']):
   if key[:2]==('F',l) and c0['x'][i]>0:print(key,c0['x'][i])
 print('incoming',[(k,c,r[str(l)]) for k,s in enumerate(c0['doc']['layers'][1])for c,r in enumerate([s['next_skip'],*s['next_read']],-1)if str(l)in r])
 if l>=158:
  print('possible',[(s,t)for (s,t),sp in c0['sp'].items()if set(f)<=sp][:20])
for ab in [(119,1),(134,1),(75,1),(134,-1),(129,2),(136,2)]:
 print(ab,'supp',sorted(c0['sp'][ab]))
 print('free',[(names[2],str(c0['x'][i]))for i,names in enumerate(c0['names'])if names[:2]==ab and c0['x'][i]>0])
