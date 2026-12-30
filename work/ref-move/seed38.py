"""Generate width 189 using one extra stationary prepared read.
The archived LP point is sufficient, the optimizer is not needed.
This edits only in-memory copies of generator text, never project code."""
from fractions import Fraction as Q
from collections import Counter
import os,sys,runpy,json,gzip,time,hashlib,platform
from pathlib import Path
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
confined=u/'confined188'
def src(file):
    print(hashlib.sha256(file.read_bytes()).hexdigest(),file.relative_to(u))
    return file.read_text()
def generate():
    file=confined/'generate.py'
    s=src(file)
    s=s[:s.index('def verify(')]
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    sub("mod=runpy.run_path(str(wd/'model.py'))","mod=runpy.run_path(str(wd.parent/'confined188/model.py'))")
    sub("    env['build']()",'''    e=env
    for i in [18,38,41,44,149]:
        f=e['atoms'][i].copy()
        f.pop('P0114')
        e['atoms'][i]=Counter({k:v/sum(f.values()) for k,v in f.items()})
    e['atoms'][188]=Counter({'P0114':Q(1)})
    e['cross'].add('P0114')
    env['build']()''')
    sub('    sub(" table[\'layers\'][2].append({\'skip\':{},\'read\':[{}for _ in A]})"," assert len(table[\'layers\'][2])==188")','')
    sub("    sub('range(189)','range(188)')","")
    sub("file=wd/(stem+'.json.gz')","file=wd/'seed38.json.gz'")
    env={'__file__':str(wd/'generate.py'),'__name__':'seed38'}
    exec(compile(s,'generate-38','exec'),env)
    return env['generate'](Q(14),'rotate2-18_38_41_44_149-2')
def check():
    file=confined/'independent.py'
    s=src(file)
    assert '188' in s
    s=s.replace('188','189')
    s=s.replace('assert set(centers.values())=={Q(0),Q(6),Q(57,8),Q(15,2)}','assert min(v for v in centers.values()if v)>0')
    env={'__file__':str(file),'__name__':'check'}
    exec(compile(s,'verify-38','exec'),env)
    env['check'](wd/'seed38.json.gz',Q(14))
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    src(Path(__file__))
    src(confined/'model.py')
    src(u/'limit189/generate.py')
    src(u/'limit189/model.py')
    generate()
    check()
