"""Negative controls. No edits to certificates, sources or past output."""
from pathlib import Path
from copy import deepcopy
from fractions import Fraction as Q
import json,sys,runpy,os,subprocess
if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'extension.py'))
c,alg,real,enc,a,b=[env[k]for k in ('c','alg','real','enc','a','b')]
unit=env['sec']['unit']
co=runpy.run_path(str(here/'coarsen.py'))
n=0
def expect(desc,fn,errors=(AssertionError,)):
    global n
    try:fn()
    except errors as e:
        print('PASS rejected',desc,type(e).__name__,flush=True)
        n+=1
    else:raise AssertionError('mutant accepted: '+desc)
def invalid(args):
    r=subprocess.run([sys.executable,'-IBS',str(here/'choose.py'),*args],capture_output=True)
    assert r.returncode==2 and b'error:' in r.stderr and not r.stdout and b'Traceback' not in r.stderr
    raise ValueError('rejected in CLI')
vs='0,1,0,0'
for tag,args in [
  ('width below range',['--emit','186','1/44',vs,vs]),
  ('width above range',['--emit','190','1',vs,vs]),
  ('small cap 187',['--emit','187','1/44',vs,vs]),
  ('small cap 188',['--emit','188','3/134',vs,vs]),
  ('small cap 189',['--emit','189','1/50',vs,vs]),
  ('price mismatch',['--emit','187','3/130',vs,vs,'--price21']),
  ('unclaimed tail',['--emit','188','3/90',vs,vs]),
  ('undefined ratio',['--emit','189','7/0',vs,vs]),
  ('unrecognized root',['--emit','187','Bstar',vs,vs]),
  ('bad profile',['--emit','188','Bstar','1/2,1/3,0,0',vs]),
  ('signed profile',['--emit','189','1','-1,2,0,0',vs]),
  ('bad denominator',['--emit','189','1/7',vs,'0,0,1/0,0']),
  ('missing target',['--price21']),
  ('illegal pair of modes',['--emit','188','1/44',vs,vs,'--all'])]:
    expect(tag,lambda:invalid(args),(ValueError,))
for pair in ((-1,0),(0,-1),(-1,-1)):
    expect('negative budget '+str(pair),lambda:co['limit'](*pair),(ValueError,))
for x in ('00','0/2','1/1','2/4','1~0','1~2/2','0.5','-0','1~1~0','1/0','nan','1e-4'):
    expect('noncanonical '+x,lambda:alg['parts'](x))
expect('past root',lambda:alg['builder'](alg['H']+Q(1,10**20)))
expect('domain just below five',lambda:alg['builder'](5-Q(1,10**20)))
doc=alg['builder'](alg['H'])(a,b)
raw=enc(doc)
def check(x):
    return alg['verify'](x if type(x)==bytes else enc(x),a,b)
assert check(raw)
expect('wrong p against intact table',lambda:alg['verify'](raw,unit(1),b))
expect('wrong q against intact table',lambda:alg['verify'](raw,a,unit(1)))
expect('false width',lambda:alg['verify'](raw,a,b,187))
expect('duplicate JSON key',lambda:check(b'{"k":5,'+raw[1:]))
def perturb(level,part,how):
    d=deepcopy(doc)
    for row in d['layers'][level]:
        for x in ([row[part]]if part.endswith('skip') else row[part]):
            if len(x)<2:continue
            u,v=list(x)[:2]
            left,right=real(x[u]),real(x[v])
            if how=='sum':
                shift=left/17
                x[u],x[v]=str(left-shift),str(right+shift)
                assert real(x[u])+real(x[v])==left+right
            elif how=='duplicate':
                x['0'+u]=x.pop(u)
            elif how=='negative':
                x[u],x[v]=str(-left),str(right+2*left)
            else:raise ValueError(how)
            return d
    raise ValueError('no row '+part)
for level,part in ((0,'next_read'),(1,'read'),(1,'next_read'),(2,'read'),(2,'skip')):
    for how in ('sum','duplicate','negative'):
        altered=perturb(level,part,how)
        expect(' '.join(map(str,(level,part,how))),lambda:check(altered))
def alter():
    d=deepcopy(doc)
    for j in (187,186):
        for row in d['layers'][2][j]['read']:
            u,v=list(row)[:2]
            delta=real('0~1/10000000000000000')
            row[u]=str(real(row[u])+delta)
            row[v]=str(real(row[v])-delta)
            assert real(row[v])>0
    return d
d=alter()
expect('tiny balanced pair of irrational changes',lambda:check(d))
d=deepcopy(doc)
d['layers'][2][170]['read'][0].update({'125':'1'})
expect('last letter absent from read histogram',lambda:check(d))
d=deepcopy(doc)
del d['layers'][2][0]
expect('deleted terminal label',lambda:check(d))
d=deepcopy(doc)
d['layers'][2][-1]['next_skip']={}
expect('terminal continuation',lambda:check(d))
print('PASS negative controls',n)
assert n==54
