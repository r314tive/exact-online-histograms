"""Small offline replay driver for theorem modules with a fixed dependency list."""
from pathlib import Path
import os
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
basis=runpy.run_path(str(ROOT/'tails/replay.py'))
check,sha,EF,BANNER=[basis[k] for k in ('check','sha','EF','BANNER')]
FOUNDATIONS=basis['FOUNDATIONS']


def sources(directory,dependencies,items,report,total):
    src=dict(dependencies)
    names=[]
    for stem in (*items,report):
        file=stem+'.lean'
        body=(directory/file).read_bytes()
        text=body.decode('utf-8')
        check(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',text),file)
        check(file not in src,'duplicate',file)
        src[file]=body
        if stem!=report:
            ns=re.findall(r'^namespace (\S+)$',text,re.M)
            check(len(ns)==1,file)
            names.extend(ns[0]+'.'+a for a in re.findall(r'^theorem (\S+)',text,re.M))
    declared=re.findall(r'^#print axioms (\S+)$',src[report+'.lean'].decode(),re.M)
    check(declared==names and len(names)==len(set(names))==total,'report roster')
    return src,names


def audit(rows,names):
    check(len(rows)==len(names),'axiom report length')
    for line,name in zip(rows,names):
        if line==f"'{name}' does not depend on any axioms":
            continue
        basis['audit']([line],[name])


def validate(text,src,names,footer):
    rows=text.splitlines()
    check(rows[0]=='EF '+EF and 'version 4.19.0,' in rows[1] and '6caaee842e94' in rows[1],
          'header')
    inventory=['CHECKED '+k+' '+sha(v) for k,v in src.items()]
    check(rows[2]==BANNER and rows[3:3+len(src)]==inventory,'source roster')
    audit(rows[3+len(src):-1],FOUNDATIONS+names)
    check(rows[-1]==footer,'completion')


def run(src,names,footer):
    if len(sys.argv)!=1 or sys.version_info<(3,11):
        raise SystemExit('Use CPython 3.11 or later with no arguments.')
    lean=shutil.which('lean')
    check(lean,'Lean 4.19.0 is required')
    env=os.environ.copy()
    paths=[Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    paths=[p for p in paths if not any((p/f).with_suffix('.olean').exists() for f in src)]
    check(any((p/'Mathlib/Algebra/BigOperators/Field.olean').is_file() for p in paths),
          'Use the Mathlib environment of EF.')
    raw=sp.check_output([lean,'--version'],text=True).strip()
    check('version 4.19.0,' in raw and '6caaee842e94' in raw,'Lean version',raw)
    print('EF',EF)
    print(raw)
    print(BANNER,flush=True)
    report=next(reversed(src))
    with tempfile.TemporaryDirectory(prefix='draws-') as name:
        work=Path(name)
        (work/'lean-toolchain').write_text('leanprover/lean4:v4.19.0\n',encoding='ascii')
        env['LEAN_PATH']=os.pathsep.join(map(str,[work]+paths))
        check(sp.check_output([lean,'--version'],cwd=work,env=env,text=True).strip()==raw,
              'toolchain changed')
        flags=[lean,'--exitOnPanic','-t0','-s65536','-DwarningAsError=true',
               '-DElab.async=false','-j1']
        foundations=[]
        for file,body in src.items():
            f=work/file
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(body)
            target=str(Path(file).with_suffix('.olean'))
            r=sp.run(flags+['-o',target,file],cwd=work,env=env,text=True,
                     stdout=sp.PIPE,stderr=sp.STDOUT)
            if r.returncode or (r.stdout and file not in (report,'proofs/Attainment.lean')):
                print(r.stdout,flush=True)
                raise ValueError(('unexpected Lean output',file,r.returncode))
            check((work/target).stat().st_size>0,'compile',file)
            print('CHECKED',file,sha(body),flush=True)
            if file=='proofs/Attainment.lean':
                foundations=r.stdout.splitlines()
                audit(foundations,FOUNDATIONS)
            if file==report:
                audit(foundations+r.stdout.splitlines(),FOUNDATIONS+names)
                print(*foundations,sep='\n')
                print(r.stdout,end='',flush=True)
    print(footer)
