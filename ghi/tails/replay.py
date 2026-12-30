"""Verify the distributional extension without rebuilding the EF witnesses.

Uses the unmodified EF archive, 9 personal modules from iid, then 15 local
modules including two generated ones and the axiom audit. Run inside a
Mathlib environment matching EF. See README.ru.md for the precise scope.
"""
from pathlib import Path
import hashlib
import os
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
IID = runpy.run_path(str(BASE/'iid/replay.py'))
EF,check,sha = [IID[k] for k in ('EF','check','sha')]
FOUNDATIONS = IID['FOUNDATIONS']
MODULES = ('Reflected','Closer','FoldPair','MatchStep','TraceOrder','UniformPath',
           'WordTail','AttainedTails','Digits','Distribution','Rows','PackedTable',
           'Chunked','Threshold15','Reports')
PACK = '11c53a9479b9db6ec42651a6684420d708c425da1cc0ce205ce3c23cf2fadda2'
CHUNK = 'f522697786b3fe9797b16e855297d0b5dcc80362cd62aad6faf293266f606d10'
BIND = runpy.run_path(str(HERE/'bindtail.py'))
BANNER = 'LEAN FLAGS -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true'
PASS = ('PASS 31 archived sources, 9 mean modules, 15 tail modules, 324 packed rows, '
        '8035 atoms, 2 foundation and 95 tail reports, balanced mutation rejected')
CONTROL = 'REJECT Lean: table15 = alter is false. Word counts +1 at 0, -1 at 24. '
FREE = 'Draws.Distribution.supplied_eq'


def sources():
    data,_ = IID['sources']()
    del data['Observe.lean']
    names = []
    for k in MODULES:
        if k=='PackedTable':
            body = runpy.run_path(str(HERE/'propose.py'))['generate']().encode('utf-8')
            check(sha(body)==PACK and body.count(b'private theorem row')==324,
                  'packed histogram proposals')
        elif k=='Chunked':
            body = BIND['generate'](HERE/'words.csv').encode('utf-8')
            check(sha(body)==CHUNK, 'CSV to checked numeral')
        else:
            body = (HERE/(k+'.lean')).read_bytes()
        src = body.decode('utf-8')
        check(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',src), k)
        data[k+'.lean'] = body
        if k!='Reports':
            ns = re.findall(r'^namespace (\S+)$',src,re.M)
            check(len(ns)==1,k)
            names.extend(ns[0]+'.'+a for a in re.findall(r'^theorem (\S+)',src,re.M))
    report = re.findall(r'^#print axioms (\S+)$',data['Reports.lean'].decode(),re.M)
    check(report==names and len(names)==len(set(names))==95 and FREE in names,
          'theorem names')
    check(len(data)==55, 'source count')
    return data,names


def control():
    z = BIND['read'](HERE/'words.csv')
    check(z % (1<<35)==6472557125 and (z >> (35*24)) % (1<<35)==171600,
          'mutant starting counts')
    alter = z + 1 - (1 << (35*24))
    return ('import PackedTable\nnamespace Draws.Distribution\n'
            'set_option maxHeartbeats 1500000\ndef alter : ℕ :=\n  '+
            BIND['literal'](alter).replace('\n','\n  ')+
            '\ntheorem shifted : table15 = alter := by decide +kernel\n'
            'end Draws.Distribution\n').encode('utf-8')


def audit(rows,names):
    check(len(rows)==len(names),'axiom report length')
    for line,name in zip(rows,names):
        if name==FREE:
            check(line==f"'{name}' does not depend on any axioms", name)
        else:
            IID['audit']([line],[name])


def validate(text):
    src,names = sources()
    rows = text.splitlines()
    check(rows[0]=='EF '+EF and 'version 4.19.0,' in rows[1] and '6caaee842e94' in rows[1],
          'header')
    inventory = ['CHECKED '+k+' '+sha(v) for k,v in src.items()]
    check(rows[2]==BANNER and rows[3:3+len(src)]==inventory,'source roster')
    audit(rows[3+len(src):-2],FOUNDATIONS+names)
    check(rows[-2]==CONTROL+sha(control()) and rows[-1]==PASS,'completion')


def main():
    if len(sys.argv)!=1 or sys.version_info<(3,11):
        raise SystemExit('Use CPython 3.11 or later with no arguments.')
    lean = shutil.which('lean')
    check(lean, 'Lean 4.19.0 is required')
    env = os.environ.copy()
    src,names = sources()
    paths = [Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    paths = [p for p in paths if not any((p/f).with_suffix('.olean').exists() for f in src)]
    check(any((p/'Mathlib/Algebra/BigOperators/Field.olean').is_file() for p in paths),
          'Use the Mathlib environment of EF.')
    raw = sp.check_output([lean,'--version'],text=True).strip()
    check('version 4.19.0,' in raw and '6caaee842e94' in raw, 'Lean version',raw)
    print('EF',EF)
    print(raw)
    print(BANNER,flush=True)
    with tempfile.TemporaryDirectory(prefix='draws-') as name:
        work = Path(name)
        (work/'lean-toolchain').write_text('leanprover/lean4:v4.19.0\n',encoding='ascii')
        env['LEAN_PATH'] = os.pathsep.join(map(str,[work]+paths))
        check(sp.check_output([lean,'--version'],cwd=work,env=env,text=True).strip()==raw,
              'toolchain changed')
        flags = [lean,'--exitOnPanic','-t0','-s65536','-DwarningAsError=true',
                 '-DElab.async=false','-j1']
        foundations = []
        for file,body in src.items():
            f = work/file
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(body)
            target = str(Path(file).with_suffix('.olean'))
            r = sp.run(flags+['-o',target,file],cwd=work,env=env,text=True,
                       stdout=sp.PIPE,stderr=sp.STDOUT)
            if r.returncode or (r.stdout and file not in ('Reports.lean','proofs/Attainment.lean')):
                print(r.stdout,flush=True)
                raise ValueError(('unexpected Lean output',file,r.returncode))
            check((work/target).stat().st_size>0, 'compile',file)
            print('CHECKED',file,sha(body),flush=True)
            if file=='proofs/Attainment.lean':
                foundations = r.stdout.splitlines()
                audit(foundations,FOUNDATIONS)
            if file=='Reports.lean':
                audit(foundations+r.stdout.splitlines(),FOUNDATIONS+names)
                print(*foundations,sep='\n')
                print(r.stdout,end='',flush=True)
        changed = control()
        (work/'Mistake.lean').write_bytes(changed)
        r = sp.run(flags+['Mistake.lean'],cwd=work,env=env,text=True,
                   stdout=sp.PIPE,stderr=sp.STDOUT)
        check(r.returncode==1 and re.fullmatch(
              r"Mistake.lean:\d+:\d+: error: tactic 'decide' proved that the proposition\n"
              r"  table15 = alter\nis false\n",r.stdout),'mutation has wrong result',r.stdout[:220])
        print(CONTROL+sha(changed))
    print(PASS)


if __name__ == '__main__':
    main()
