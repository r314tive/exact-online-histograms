"""Vary W_i normalization, preserving the zero-input mixture rho."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip,itertools
from pathlib import Path
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
file=wd/'tri.py'
b=runpy.run_path(str(file))
env=b['law'].__globals__
def law(i):
    Z=b['Counter']()
    rho=env['rho'].copy()
    rho[0]=scale-1
    for c in b['A']:
        if c!=i:Z[c,b['Uold'][i]]=Q(1)
        else:
            for j in b['A']:
                if i!=j:Z[c,b['Uold'][j]]=rho[j]/(scale-rho[i])
    return +Z
env['law']=law
face=runpy.run_path(str(u/'common/rows.py'))
for tx in sys.argv[1:]:
 t,s,h=map(Q,tx.split(','))
 print('TRY',t,s,h,flush=True)
 scale=s
 b['configure'](t)
 b['choose'](h,h)
 try:r=b['solve'](face)
 except ValueError as ex:print('invalid',ex);continue
 if r:
    b['save'](r,'extra-'+tx.replace('/','_').replace(',','-'))
    break
