"""Fit fixed ordinary zero-input convention with distinct exceptional interpolation."""
from fractions import Fraction as Q
import runpy,gzip,json,os,sys,ast,time
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
b=runpy.run_path(str(wd/'tri.py'))
env=b['env'];z=b['z'];g=b['initial'].__globals__
def initial(b0,c):
    old_rho=g['rho']
    g['rho']=[Q(),Q(),Q(1),Q(),Q()]
    old_law=g['law']
    g['law']=lambda i:z['rz'](i,Q(1))
    b['initial'](b0,c)
    g['law']=old_law
    g['rho']=old_rho
def points(t,x):
    b['configure'](t)
    b['choose'](x,Q())
    d=runpy.run_path(str(wd/'diag.py'))
    d['solve'].__globals__['b']=dict(b,initial=initial)
    return d['solve']
if __name__=='__main__':
    face=runpy.run_path(str(u/'common/rows.py'))
    for tx in sys.argv[1:]:
        t,x=map(Q,tx.split(','))
        print('TRY',t,x,flush=True)
        try:out=points(t,x)(face)
        except ValueError as ex:print('invalid',ex);continue
        if out:
            name=('decouple-'+str(t)+'-'+str(x)).replace('/','_')
            b['save'](out,name)
            break
    print('spent',time.process_time())
