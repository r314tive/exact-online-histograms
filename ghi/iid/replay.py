"""Recheck the personal note on iid savings from the unmodified EF archive.

CPython 3.11+, Lean 4.19.0, Mathlib as fixed by EF. In a separate extraction
of EF, complete dependencies.sh and then run this file with lake env.
All generated .olean files are confined to an empty scratch directory.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
EF = '85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
MODULES = ('PairMean','PairMove','Equalize','Gain','Envelope','Reading','Five',
           'Table','Reading15','Observe')
TABLE = '2cc07282d2e1dc8dd8c15002484dc5da59c10bb7ab697e5273ff24dac6cb3aed'
AXIOMS = {'propext','Quot.sound','Classical.choice'}
FOUNDATIONS = ['CF6753.Sparse.Horizon.realize','CF6753.Sparse.Horizon.Attained.minima']


def check(test, *msg):
    if not test:
        raise ValueError(msg)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def sources():
    path = BASE/'EF/upload/private-weights-lean.zip'
    with path.open('rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest() == EF, 'wrong EF archive')
    with zipfile.ZipFile(path) as z:
        pkg = json.loads(z.read('lake-manifest.json'))['packages']
        check([p['rev'] for p in pkg if p['name']=='mathlib'] ==
              ['c44e0c8ee63ca166450922a373c7409c5d26b00b'], 'wrong Mathlib revision')
        data = {}
        def add(k):
            path = k.replace('.','/')+'.lean'
            if path in data or k.split('.')[0] in ('Lean','Std','Mathlib','Init'):
                return
            body = z.read(path)
            for imp in re.findall(r'^import (\S+)',body.decode('utf-8'),re.M):
                add(imp)
            data[path] = body
        add('Peak')
        add('CF6753.Minimax')
        check(len(data)==31, 'EF dependency closure')
    names = []
    for k in MODULES:
        if k=='Table':
            body = runpy.run_path(str(HERE/'offer.py'))['generate']().encode('utf-8')
            check(sha(body)==TABLE and body.count(b'private theorem ')==324,
                  'arithmetic proposals')
        else:
            body = (HERE/(k+'.lean')).read_bytes()
        data[k+'.lean'] = body
        ns = []
        for line in body.decode('utf-8').splitlines():
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            if ns and line=='end '+ns[-1]:
                ns.pop()
            if line.startswith('theorem '):
                names.append('.'.join([*ns,line.split()[1]]))
    report = re.findall(r'^#print axioms (\S+)$',data['Observe.lean'].decode(),re.M)
    check(report==names and len(names)==len(set(names))==74,'theorem names')
    check(len(data)==41, 'source count')
    return data,names


def audit(rows,names):
    check(len(rows)==len(names),'axiom report length')
    for line,name in zip(rows,names):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        check(m and m[1]==name and set(m[2].split(', '))<=AXIOMS,'axiom report',line)
        if name.startswith('Draws.Five.'):
            check(set(m[2].split(', '))==AXIOMS,name)


def validate(text):
    src,names = sources()
    rows = text.splitlines()
    check(rows[0]=='EF '+EF and 'version 4.19.0,' in rows[1] and '6caaee842e94' in rows[1],
          'header')
    inventory = ['CHECKED '+k+' '+sha(v) for k,v in src.items()]
    check(rows[2]=='LEAN FLAGS -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true', 'trust')
    check(rows[3:3+len(src)]==inventory,'source roster')
    audit(rows[3+len(src):-1],FOUNDATIONS+names)
    check(rows[-1]=='PASS 31 archived sources, 10 local modules, 324 checked rows, 2 foundation and 74 local reports',
          'completion')


def main():
    if len(sys.argv)!=1 or sys.version_info<(3,11):
        raise SystemExit('Use CPython 3.11 or later with no arguments.')
    lean = shutil.which('lean')
    check(lean, 'Lean 4.19.0 is required')
    env = os.environ.copy()
    paths = [Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    paths = [p for p in paths if not ((p/'CF6753').exists() or
             any((p/(s+'.olean')).exists() for s in (*MODULES,'Peak')))]
    check(any((p/'Mathlib/Algebra/BigOperators/Field.olean').is_file() for p in paths),
          'Use the Mathlib environment of EF.')
    src,names = sources()
    raw = sp.check_output([lean,'--version'],text=True).strip()
    check('version 4.19.0,' in raw and '6caaee842e94' in raw, 'Lean version',raw)
    print('EF',EF)
    print(raw,flush=True)
    print('LEAN FLAGS -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true')
    with tempfile.TemporaryDirectory(prefix='draws-') as name:
        work = Path(name)
        (work/'lean-toolchain').write_text('leanprover/lean4:v4.19.0\n',encoding='ascii')
        env['LEAN_PATH'] = os.pathsep.join(map(str,[work]+paths))
        check(sp.check_output([lean,'--version'],cwd=work,env=env,text=True).strip()==raw,
              'toolchain changed')
        foundations = []
        for file,body in src.items():
            f = work/file
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(body)
            target = str(Path(file).with_suffix('.olean'))
            cmd = [lean,'--exitOnPanic','-t0','-s65536','-DwarningAsError=true','-DElab.async=false',
                   '-j1','-o',target,file]
            r = sp.run(cmd,cwd=work,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
            if r.returncode or (r.stdout and file not in ('Observe.lean','proofs/Attainment.lean')):
                print(r.stdout,flush=True)
                raise ValueError(('unexpected Lean output',file,r.returncode))
            check((work/target).stat().st_size>0, 'compile',file)
            print('CHECKED',file,sha(body),flush=True)
            if file=='proofs/Attainment.lean':
                foundations = r.stdout.splitlines()
                audit(foundations,FOUNDATIONS)
            if file=='Observe.lean':
                audit(foundations+r.stdout.splitlines(),FOUNDATIONS+names)
                print(*foundations,sep='\n')
                print(r.stdout,end='',flush=True)
    print('PASS 31 archived sources, 10 local modules, 324 checked rows, 2 foundation and 74 local reports')


if __name__ == '__main__':
    main()
