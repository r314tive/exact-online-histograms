from fractions import Fraction as Q
import runpy,gzip,json,sys
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
z=runpy.run_path(str(u/'ref-move/zero.py'))
env=z['init'].__globals__
e=runpy.run_path(str(u/'confined188/model.py'))['model'](Q(14))
runpy.run_path(str(wd/'pair.py'))['amend'](e)
def init(t,a=Q(2,11),b=Q(2,11)):
    z['init'](189,t,a,b)
    env['N']=188
def initial(b,c):
    z['initial'](b,c)
    c.pop()
    for i,law in e['atoms'].items():
        if i in (159,160,161):continue
        row=c[i]={'skip':{},'read':[{} for _ in range(5)]}
        for k,x in law.items():
            w=tuple(map(int,k[1:]))
            if k[0]=='S':row['skip'][str(z['index'](w))]=str(x)
            else:
                assert k[0]=='P'
                for j in range(5):z['readcoeff'](row,j,w,x)
if __name__=='__main__':
    env['initial']=initial
    face=runpy.run_path('common/rows.py')
    for t0 in sys.argv[1:]:
        t=Q(t0)
        init(t)
        try:out=z['solve']()
        except ValueError as ex:print('invalid',ex);continue
        if out:
            data=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
            file=wd/('pfit-'+str(t).replace('/','_')+'.json.gz')
            if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
            assert gzip.decompress(file.read_bytes())==data
            break
