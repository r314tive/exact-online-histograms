"""Only simple.json.gz and the project's standard rational checker are needed."""
from pathlib import Path
from fractions import Fraction as Q
import gzip, hashlib, json, os, runpy
assert __debug__
wd=Path(__file__).resolve().parent
raw=gzip.decompress((wd/'simple.json.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='393b7a095711bb88e7aa7f1665ea9ea98b2ed772bbb3281bfefcffa4462afa15'
doc,rows=json.loads(raw)
D,d=Q(203,20),Q(9541,820)
assert 7*D*D-(d+64)*D+4*d==0 and 14*D>d+64
assert 116-8*D-3*d==-Q(87,820)
assert 2*d/D-2==Q(12,41)<Q(3,10)
assert Q(doc['layers'][1][33]['next_read'][0]['175'])*Q(123,2)==Q(9377,820)
assert 2/D==Q(40,203) and 3/(150-4*d)==Q(615,21209)
print('D, d, eps, d_t, F, Lp, Lq',D,d,2*d/D-2,d-Q(1,5),116-8*D-3*d,2/D,3/(150-4*d))
runpy.run_path(str(wd.parent/'read-joint89'/'verify.py'))['verify'](doc,rows,2/D,3/(150-4*d))
