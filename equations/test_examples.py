"""Independent data and rank checks. From this directory use python3 -IBS test_examples.py."""
import hashlib,sys,runpy,subprocess
from copy import deepcopy
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
ver=runpy.run_path(str(here/'verify_example.py'))
decode,check=ver['decode'],ver['check']
def pipe(*args,valid=True):
    p=subprocess.run([sys.executable,'-IBS',str(here/'examples.py'),*map(str,args)],
                     capture_output=True,check=False)
    if not valid:
        assert p.returncode==2 and b'error:' in p.stderr and not p.stdout
        print('PASS rejected CLI',args)
        return
    assert p.returncode==0 and not p.stderr,(args,p.stderr[:300])
    return p.stdout

for bad in ((2,3),(3,2),(4,1),(1,8),(3,-1),(2,4,'--signed'),(3,4,'--grid-variant'),('x',2)):
    pipe(*bad,valid=False)

default=[(2,4),(2,5),(2,6),(2,8),(3,3,'--signed'),(3,3),(3,4),(3,5),(4,2),(4,3),
         (5,2),(5,3),(6,2),(7,2),(2,4,'--grid-variant'),(2,5,'--grid-variant'),(3,5,'--grid-variant')]
big=[(2,11),(3,6),(4,4),(8,2)]
if sys.argv[1:] not in ([],['--large']):raise SystemExit("test_examples.py [--large]")
for args in (big if sys.argv[1:] else default):
    raw=pipe(*args)
    obj=decode(raw)
    nodes=decode(pipe(*args,'--points-only'))
    rest=dict(obj)
    del rest['polynomials']
    assert nodes==rest
    p,r=check(obj)
    print("PASS instance",args,obj['family'],len(obj['barycentric']),p,r,
          hashlib.sha256(raw).hexdigest(),flush=True)
d=decode(pipe(3,3,'--signed'))
def reject(obj,reason):
    try:check(obj)
    except (AssertionError,ValueError,TypeError):
        print('PASS rejected',reason)
        return
    raise AssertionError('bad instance accepted: '+reason)
for idx in range(6):
    t=deepcopy(d)
    f=t['polynomials']
    if idx==0:f[1]=f[0]
    elif idx==1:f.pop()
    elif idx==2:f[0][0][0]=str(-int(f[0][0][0]))
    elif idx==3:f[0][0][1]=[0,2,2]
    elif idx==4:f[0].append(f[0][0])
    else:f[0][0][1]=[0,-1,0]
    reject(t,('dependent','omitted','wrong coefficient','degree','duplicate term','negative exponent')[idx])
for idx in range(7):
    t=deepcopy(d)
    row=t['barycentric']
    if idx==0:row[1]=row[0]
    elif idx==1:row[0][2]='0'
    elif idx==2:row[0][-1]='3/5'
    elif idx==3:t['chart']['scale']=17
    elif idx==4:t['format']=True
    elif idx==5:row[0][1]='2/16'
    else:t['family']='cyclic-2'
    reject(t,('duplicate','boundary','sum','chart','boolean version','noncanonical','other grid')[idx])
t=decode(pipe(4,3))
t['prime']=7
reject(t,'bad prime')
try:decode('{"D":2,"D":3}')
except AssertionError:print('PASS rejected duplicate JSON member')
else:raise AssertionError
print("PASS all requested examples and controls")
