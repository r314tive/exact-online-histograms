from fractions import Fraction as Q
import runpy,gzip,json,os,sys,ast,time
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
g=runpy.run_path(str(u/'ref-move/opt.py'))
e=g['build']()
opt=g['solve'](e)
for i in '234':
  for j in ('1'+''.join(k for k in '234'if k!=i)):
    v=e['V'](i,j)
    obj={('N',i,v):12,(('N',j,v)if j!='1' else ('own',v)):12}
    for l in ['E','G']:
        flag=1 if l=='E'else -1
        target=Counter({k:10000*x for k,x in obj.items()})
        for v0 in (e['W'](i),e['U'](i)):target['N',i,v0]+=12*flag
        val,out=opt(target)
        vx=sum(out[k]*x for k,x in obj.items())
        diff=(val-10000*vx)/flag
        print('BUDGET',i,j,l,'v',vx,'excess',diff-78,'min B',390-diff if l=='E'else 174+vx+diff)
