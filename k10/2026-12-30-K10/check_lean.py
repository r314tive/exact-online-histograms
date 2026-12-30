"""Elaborate References.lean from source in the existing pinned Mathlib environment."""
from pathlib import Path
import os,hashlib,sys,re,shutil,subprocess
HERE=Path(__file__).resolve().parent
PINS={'References.lean':'94d01a4b654f6fd103db22151fb4ef802238578205adff9c5f325040f693085e',
      'Inspect.lean':'cda716da25f277b5361cc64b145034e5079615c5469ee2942ab23cc28cd5445d'}
UNITS={'References':(87,413,'Link.exactly_one')}
ALLOWED={'propext','Quot.sound','Classical.choice'}


def need(ok,*detail):
    if not ok:raise ValueError(detail)


def inventory(unit):
    for k,h in PINS.items():
        p=HERE/k
        need(p.is_file() and not p.is_symlink() and hashlib.sha256(p.read_bytes()).hexdigest()==h,k)
    count,_,key=UNITS[unit]
    thms=[]
    ns=''
    for line in (HERE/(unit+'.lean')).read_text().splitlines():
        if line.startswith('namespace '):
            need(not ns,'unexpected nesting')
            ns=line.split()[1]
        if line.startswith('end '):
            need(line.split()[1]==ns,'namespace closure')
            ns=''
        if line.startswith('theorem '):thms.append(ns+'.'+line.split()[1])
    need(not ns and 'Occurrence.byte_inverse' in thms and 'Ambiguity.min_bytes_code' in thms,'proof list')
    need(len(thms)==count==len(set(thms)) and key in thms,'declarations')
    return thms


def receipt(unit,lines,thms):
    n,total,_=UNITS[unit]
    need(len(lines)==len(thms)+1,'output count')
    for t,line in zip(thms,lines[:-1],strict=True):
        match=re.fullmatch(r'TERM ([A-Za-z0-9._]+) #\[(.*)\]',line)
        need(match and match[1]==t,'theorem name',line)
        deps=set(match[2].split(', ')) if match[2] else set()
        need(deps<=ALLOWED,'axiom',line)
    need(lines[-1]==f'PASS {unit}.lean trust=0 declarations={total} reports={n}','inspector status')


def main():
    need(len(sys.argv)==1 and sys.version_info>=(3,11),'CPython 3.11+')
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']='leanprover/lean4:v4.19.0'
    dirs=[Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    dirs=[p for p in dirs if p!=HERE and not (p/'CF6753').exists()]
    need(any((p/'Mathlib/Data/Fintype/Pi.olean').is_file() for p in dirs),'use lake env in the pinned Mathlib project')
    env['LEAN_PATH']=os.pathsep.join(map(str,dirs))
    lean=shutil.which('lean')
    need(lean,'missing Lean')
    version=subprocess.check_output([lean,'--version'],text=True,env=env,cwd=HERE).strip()
    need('version 4.19.0,' in version and '6caaee842e94' in version,'Lean version',version)
    print(version,flush=True)
    for unit in UNITS:
        thms=inventory(unit)
        cmd=[lean,'--exitOnPanic','-t0','-j1','-s65536','-DElab.async=false',
             '-DwarningAsError=true','--run','Inspect.lean',unit+'.lean',*thms]
        proc=subprocess.run(cmd,cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=proc.stdout.decode()
        print(out,end='',flush=True)
        proc.check_returncode()
        receipt(unit,out.splitlines(),thms)
    print('VERIFIED 87 theorems on reference conversion, strict bytes and the number of spellings')


if __name__=='__main__':main()
