"""Elaborate the extra tests with the original K10 source in a disposable copy."""
from pathlib import Path
import tempfile,hashlib,sys,os,re,shutil,subprocess as sp
if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use CPython 3.11+ with assertions enabled')
D=Path(__file__).resolve().parent
K=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else D/'2026-12-30-K10'
source=(K/'References.lean').read_bytes()
ins=(K/'Inspect.lean').read_bytes()
checks=(D/'Regression.lean').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(source)=='94d01a4b654f6fd103db22151fb4ef802238578205adff9c5f325040f693085e'
assert sha(ins)=='cda716da25f277b5361cc64b145034e5079615c5469ee2942ab23cc28cd5445d'
assert sha(checks)=='9aac3cda43b78764110a9927d917fe61b5d8be8a628b2613ec4b3a1265340715'
assert len(sys.argv) in (1,2)
env=os.environ.copy()
env['ELAN_TOOLCHAIN']='leanprover/lean4:v4.19.0'
env['LEAN_PATH']=os.pathsep.join(str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p)
lean=shutil.which('lean')
ver=sp.check_output([lean,'--version'],text=True,env=env)
assert '6caaee842e94' in ver
print(ver.strip(),flush=True)
extra=['Regression.'+n for n in re.findall(r'^theorem (\w+)',checks.decode(),re.M)]
assert len(extra)==len(set(extra))==10
print('SOURCE',sha(source),'TESTS',sha(checks),'INSPECTOR',sha(ins),flush=True)
def probe(folder,name,body,names,reason=None):
    f=folder/(name+'.lean')
    with f.open('xb') as out:out.write(body)
    p=sp.run([lean,'--exitOnPanic','-t0','-j1','-s65536','-DElab.async=false',
                  '-DwarningAsError=true','--run','Inspect.lean',f.name,*names],
             cwd=folder,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    if reason is None:
        print(p.stdout,flush=True)
        p.check_returncode()
        required='PASS '+f.name+' trust=0 declarations='+('424' if name=='Combined' else '1')+' reports='+str(len(names))
        assert p.stdout.strip().splitlines()[-1]==required
        assert len(p.stdout.strip().splitlines())==len(names)+1
        for line in p.stdout.strip().splitlines()[:-1]:
            mt=re.fullmatch(r'TERM ([A-Za-z0-9._]+) #\[(.*)\]',line)
            assert mt and (not mt[2] or set(mt[2].split(', '))<={'propext','Quot.sound','Classical.choice'})
        assert [l.split()[1] for l in p.stdout.splitlines() if l.startswith('TERM ')]==names
    else:
        diagnostics={
            'Missing':('theorem is not local to the module: specimen2',),
            'Definition':('not a registered theorem: specimen',),
            'ExtraAxiom':('unexpected axiom spare',),
            'Unproved':("declaration uses 'sorry'",),
            'FalseEquality':("tactic 'decide' proved that the proposition","[0, 1, 1] = [0, 1, 2]","is false")}
        messages=diagnostics[name]
        if p.returncode==0 or reason not in p.stdout or any(t not in p.stdout for t in messages):
            print(p.stdout)
            raise RuntimeError(name)
        print('REJECT',name,*messages,flush=True)
with tempfile.TemporaryDirectory(prefix='column checks ') as root:
    place=Path(root)
    (place/'Inspect.lean').write_bytes(ins)
    probe(place,'Combined',source+b'\n'+checks,extra)
    imports=source.split(b'\n\n')[0]+b'\n\n'
    probe(place,'Positive',imports+b'theorem specimen : True := True.intro\n',['specimen'])
    for k,content,sym,expect in [
        ('Missing', 'theorem specimen : True := True.intro','specimen2','theorem is not local'),
        ('Definition', 'def specimen : Prop := True','specimen','not a registered theorem'),
        ('ExtraAxiom', 'axiom spare : True\ntheorem specimen : True := True.intro','specimen','unexpected axiom'),
        ('Unproved', 'theorem specimen : False := by sorry','specimen','elaboration failed'),
        ('FalseEquality', 'theorem specimen : ([0,1,1] : List ℕ) = [0,1,2] := by decide','specimen','elaboration failed')]:
        probe(place,k,imports+content.encode()+b'\n',[sym],expect)
print('COMPLETE',len(extra),'additional theorems, one positive and five negative inspector controls')

