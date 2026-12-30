from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('fullfit.py'))).items()if not k.startswith('__')})
from collections import Counter,defaultdict
def capture():
    src=Path('fullfit.py').read_text() if False else (d/'fullfit.py').read_text()
    src=src[src.index('def kenv()'):src.index('def seek_old()')].replace("    exec(code,z)","    code=code.replace(\"    if current.get('x'):\",\"    return current\\n    if current.get('x'):\")\n    exec(code,z)")
    exec(src,globals())
    env=kenv()
    b=env['b']
    face=runpy.run_path(str(u/'common/rows.py'))
    b['swap'],b['initial']=old(b,158,Q(1,2))
    return env['solve'](face)
def candidates(c0):
    names=c0['names']
    aff=c0['aff']
    by=defaultdict(set)
    for i,(s,t,l) in enumerate(names):
        if isinstance(s,int):by[l].add(i)
    for l,ixs in sorted(by.items()):
        if any(aff[i].get(-1,0)>0 and all(x>0 for x in aff[i].values())for i in ixs):continue
        print('maybe',l,len(ixs),sum(bool(aff[i])for i in ixs),sum(c0['x'][i]>0 for i in ixs))
        yield l,ixs
if __name__=='__main__':
    c0=capture()
    print('candidates',len(list(candidates(c0))))
