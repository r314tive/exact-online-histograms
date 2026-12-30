"""Refit by direct linear constraints after deleting one external label from seed38."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip
from pathlib import Path
from collections import Counter
import itertools,resource,time
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
filepath=u/'ref-move/zero.py'
z=runpy.run_path(str(filepath))
def ratio(t):
 return Q(t)
def refit(t=Q(1),save=None):
 z['init'](189,t)
 env=z['init'].__globals__
 old=env['initial']
 def initial(b,c):
    old(b,c)
    # Detach 1134 preparation. 149 supplies this old part independently.
    for l in [78,84,87,88]:
        r=c[l]
        for j,h in enumerate(r['read']):
            key=str(env['index']((1,1,3,4,j)))
            v=Q(h.pop(key))
            assert j==0 or v==v0
            v0=v
        for h in [r['skip'],*r['read']]:
            for k,v in list(h.items()):h[k]=str(Q(v)/(1-v0))
 env['initial']=initial
 src=filepath.read_text()
 src=src[src.index('def solve()'):src.index('def store(')]
 src=src.replace("    env=dict(globals(),face=face)","    src=src.replace('if not 162<=l<187 and', 'if l!=158 and not 162<=l<187 and')\n    src=src.replace('assert not', 'assert not')\n    env=dict(globals(),face=face)")
 exec(src,env)
 out=env['solve']()
 if out and save:
    file=wd/(save+'.json.gz')
    data=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('saved',file.name,'size',file.stat().st_size,'raw sha256',hashlib.sha256(data).hexdigest())
 return out
if __name__=='__main__':
 print(sys.version,platform.platform(),platform.machine(),os.nice(0))
 print('self',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 print('source',hashlib.sha256(filepath.read_bytes()).hexdigest())
 refit(Q(sys.argv[1]),sys.argv[2])
 print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
