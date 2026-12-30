"""A signed contact of some tables does not restrict every machine."""
from pathlib import Path
import os, sys, json, gzip, runpy
from hashlib import sha256
from fractions import Fraction as Q
assert __debug__
U=Path(__file__).resolve().parents[1]
verify=runpy.run_path(str(U/'read-joint89'/'verify.py'))['verify']
z=Q(4059,400)
d=z*(7*z-64)/(z-4)
e=2*d/z-2
f=116-8*z-3*d
B=3/(150-4*d)
assert e==Q(708,2459) and f==-Q(4949,983600)<0 and f+Q(2,100)>0
assert 7*z*z-(d+64)*z+4*d==0 and 4*e>1
print('F',f,'D',z,'d',d,'excess',e,'B',B,'p',2/z,'P',14,22,flush=True)
blob=(U/'critic-f'/'small.json.gz').read_bytes()
print('sha256',sha256(blob).hexdigest())
doc,axes=json.loads(gzip.decompress(blob))
verify(doc,axes,2/z,B)
print('PASS negative F, same sensitivity as D3')
