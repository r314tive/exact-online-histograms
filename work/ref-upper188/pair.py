from fractions import Fraction as Q
from collections import Counter
import runpy,gzip,json,os
from pathlib import Path
assert os.nice(0)>=15 and __debug__
wd=Path(__file__).resolve().parent
def amend(e):
 a=e['atoms']
 for i,m in [(17,2),(37,3),(40,1),(42,2)]:
  f=a[i].copy()
  f['P0113']=m*next(x for k,x in f.items()if k[0]=='S')/3
  a[i]=Counter({k:v/sum(f.values()) for k,v in f.items()})
 a[149]=Counter(P1134=Q(1))
 a[187]=Counter(P0113=Q(1,2),P0114=Q(1,2))
 e['cross'].update(['P0113','P0114','P1134'])
if __name__=='__main__':
 e=runpy.run_path('confined188/model.py')['model'](Q(14))
 amend(e)
 e['build']()
 g=runpy.run_path('ref-move/opt.py')
 opt=g['solve'](e)
 if opt:
  val,out=opt(g['target'](e,'2'),True)
  g['summ'](e,out)
  data=(json.dumps([[*k,str(v)]for k,v in out.items()],separators=(',',':'))+'\n').encode()
  dst=wd/'pair-sol.json.gz'
  if not dst.exists():dst.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
  assert gzip.decompress(dst.read_bytes())==data
