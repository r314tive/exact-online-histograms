"""One exact replay from stored nodes, and export a small rational counterexample."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, gzip, json, os, platform, runpy, sys
assert __debug__
wd=Path(__file__).resolve().parent
print('REPLAY', platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
exec_main=runpy.run_path
assert len(sys.argv)==1
p=exec_main(str(wd/'proof.py'),run_name='__main__')
exec_main(str(wd/'active4.py'),run_name='__main__')
exec_main(str(wd/'lemma.py'),run_name='__main__')
z=Q(41,4)
d=p['d'](z)
dr,dt=(4*z-d)/3,(2*z+d)/3
e=2*d/z-2
f=116-8*z-d-2*dt
gap=Q(279,8)-dr-2*d
assert d==Q(1271,100) and e==Q(12,25)
assert f==-Q(17,20) and gap==Q(1,40)
assert 28*z+5*d-348==Q(51,20)
data=p['build'](z,p['cert'])
raw=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
name=wd/'simple.json.gz'
assert name.is_file()
assert gzip.decompress(name.read_bytes())==raw
print('RATIONAL D',z,'d',d,'eps',e,'d_r',dr,'d_t',dt,'Lp',2/z,'Lq',3/(150-4*d),'Fadj',f,'G',gap,flush=True)
p['verify'](*json.loads(gzip.decompress(name.read_bytes())),2/z,3/(150-4*d))
print('PASS rational example uncompressed SHA256',hashlib.sha256(raw).hexdigest())
print('PASS all exact replays')
