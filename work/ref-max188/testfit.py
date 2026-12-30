"""Look for a 188-state base with a two-letter residual convention."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, runpy, os, platform, sys, json, gzip, time
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
d=Path(__file__).resolve().parent
u=d.parent
def checksha():
    print(platform.platform(),sys.version,os.nice(0))
    for f in [d/'testfit.py',*(u/'ref-upper188'/s for s in ('kfit2.py','kfit.py','kpack2.py','tri.py','fold.py')),u/'ref-move/zero.py',u/'ref-move/seed38.json.gz',u/'ref-displaced/spectrum/flex.py',u/'ref-displaced/spectrum/tflex.py',u/'common/rows.py']:
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
def configure(b,ratio,theta):
    b['configure'](Q(1,2))
    b['choose'](Q(2,11),Q(2,11))
    b['configure'].__globals__['rho']=(0,0,Q(1,2),ratio,Q(1,2)-ratio)
    b['choose'].__globals__['theta']=(0,0,*theta)
def save(tag,fit):
    f=d/(tag+'.json.gz')
    data=json.dumps(fit,sort_keys=True,separators=(',',':')).encode()
    if not f.exists():f.write_bytes(gzip.compress(data,mtime=0))
    assert gzip.decompress(f.read_bytes())==data
    print(tag,len(data),hashlib.sha256(data).hexdigest())
def seek():
    x=runpy.run_path(str(u/'ref-upper188/kfit2.py'))
    b=x['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    for ratio in [Q(1,2),Q(0)]:
        for t in [(Q(2,11),)*3,(Q(2,11),Q(2,11),Q(1,10)),(Q(2,11),Q(2,11),Q(1,3)),(Q(1,5),Q(1,5),Q(2,11))]:
            print('trial',ratio,*t,flush=True)
            configure(b,ratio,t)
            try:
                fit=x['solve'](face)
                if fit:
                    save('altfit',{'ratio':str(ratio),'theta':list(map(str,t)),'weights':fit})
                    return
            except (ValueError,AssertionError) as e:
                print(type(e),str(e)[:200])
if __name__=='__main__':
    checksha()
    seek()
    print('done',time.process_time())
