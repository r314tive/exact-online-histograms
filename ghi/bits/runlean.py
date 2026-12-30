"""Fresh, read-only replay of the seven local transport proofs.
In the pinned Mathlib environment, run python3 -IBS runlean.py.
Only the auxiliary inspector executes as a program. No local .olean
is an input. Every proof module is elaborated from its source.
"""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys

HERE=Path(__file__).resolve().parent
ROSTER=json.loads((HERE/'proofs.json').read_bytes())
MODULES=('Balance','CompleteRows','BitCapacity','Spread','Ordinal','Fibres','JointIndex')
ALLOWED={'propext','Quot.sound','Classical.choice'}


def need(ok,*detail):
    if not ok:raise ValueError(detail)


def inventory():
    need(set(ROSTER)==set(MODULES)|{'Inspect'},'modules')
    all_names=set()
    for k,data in ROSTER.items():
        p=HERE/(k+'.lean')
        raw=p.read_bytes()
        need(hashlib.sha256(raw).hexdigest()==data['sha256'],'source',k)
        ns=[];seen=[]
        if k=='Inspect':
            need(data['theorems']==[],'inspector theorem')
            continue
        for line in raw.decode().splitlines():
            if line.startswith('namespace '):ns.append(line.split()[1])
            if line.startswith('end '):need(ns.pop()==line.split()[1],'namespace')
            m=re.match(r'(?:@\[simp\] )?theorem (\w+)',line)
            if m:seen.append('.'.join(ns+[m[1]]))
        need(not ns and seen==data['theorems'] and not (set(seen)&all_names),'roster',k)
        all_names.update(seen)
    need(len(all_names)==88,'theorem count')
    return all_names


def check_log(text):
    expected=inventory()
    terms=[]
    index=0
    for line in text.splitlines():
        if line.startswith('TERM '):
            m=re.fullmatch(r'TERM ([A-Za-z0-9._]+) #\[(.*)\]',line)
            need(m,'term syntax',line)
            terms.append(m[1])
            deps=set(m[2].split(', ')) if m[2] else set()
            need(deps<=ALLOWED,'axiom',line)
        elif line.startswith('PASS '):
            need(index<len(MODULES),'unexpected PASS')
            k=MODULES[index]
            need(re.fullmatch(r'PASS '+k+r'\.lean trust=0 declarations=[1-9]\d* reports='+
                              str(len(ROSTER[k]['theorems'])),line),'receipt',line)
            index+=1
        else:need(not line,'unexpected output',line)
    need(index==7 and set(terms)==expected and
         terms==[t for k in MODULES for t in ROSTER[k]['theorems']],'missing or reordered result')


def main():
    need(len(sys.argv)==1 and sys.version_info>=(3,11),'CPython 3.11+')
    inventory()
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']='leanprover/lean4:v4.19.0'
    places=[Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    places=[p for p in places if not (p/'CF6753').exists() and p!=HERE]
    need(any((p/'Mathlib/Algebra/BigOperators/Field.olean').is_file() for p in places),
         'provide Mathlib in LEAN_PATH, e.g. via lake env')
    env['LEAN_PATH']=os.pathsep.join(map(str,places))
    lean=shutil.which('lean')
    need(lean,'missing Lean')
    version=subprocess.check_output([lean,'--version'],text=True,env=env,cwd=HERE).strip()
    need('version 4.19.0,' in version and '6caaee842e94' in version,'Lean version',version)
    print(version)
    out=''
    for k in MODULES:
        command=[lean,'--exitOnPanic','-t0','-j1','-s65536','-DElab.async=false',
                 '-DwarningAsError=true','--run','Inspect.lean',k+'.lean',*ROSTER[k]['theorems']]
        proc=subprocess.run(command,cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=proc.stdout.decode()
        print(output,end='',flush=True)
        need(proc.returncode==0,'kernel',k)
        out+='\n'.join(l for l in output.splitlines() if l.startswith(('TERM ','PASS ')))+'\n'
    check_log(out)
    print('VERIFIED 7 modules, 88 local theorem dependencies')


if __name__=='__main__':main()
