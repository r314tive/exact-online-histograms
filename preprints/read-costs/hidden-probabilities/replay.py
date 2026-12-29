"""Fresh validation of seven suffix certificates. All generated proof inputs are source files."""
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

sys.path.insert(0,str(Path(__file__).parent.resolve()))
from counts import counts
from tools import concrete

CASES = ('50000','22100','21110','11111','31100','32000','41000')
AXIOMS = {'propext','Quot.sound','Classical.choice'}
VERIFY_CONCRETE=os.getenv('CHECK_CONCRETE','0')
ENDPOINTS = ('simultaneous15','allFifteen','delta15')

def need(ok,*what):
    if not ok: raise ValueError(what)

def note(*a):
    print(time.strftime('%FT%T%z'), *a, flush=True)

def source_sha(f):
    with (gzip.open(f,'rb') if f.suffix=='.gz' else f.open('rb')) as h:
        return hashlib.file_digest(h,'sha256').hexdigest()

def prepare(c):
    root = Path('kernel') / f'T{c}_10'
    need(not root.exists(),root)
    sp.run([sys.executable,'-IBS','codec/audit_new.py',c],check=True)
    note('SUPPORT PASS', c)
    sp.run([sys.executable,'-IBS','convert/convert.py',c,'--out','export'],check=True)
    if VERIFY_CONCRETE=='1':concrete.check(c,Path('export'))
    sp.run([sys.executable,'-IBS','-c',
            'import sys;sys.path.insert(0,".");import splitcheck;splitcheck.generate(sys.argv[1],10)',c],check=True)
    modules = json.loads((root/'modules.json').read_text())
    reference = json.loads(Path('reference',f'source{c}.json').read_text())
    need(len(dict(modules))==len(modules)==len(reference), c,'module count')
    files = {}
    for n,deps in modules:
        need(set(deps)<=files.keys(),n,deps)
        f = root/(n+'.lean')
        if not f.exists(): f = root/(n+'.lean.gz')
        need(source_sha(f)==reference[n], f,'source hash')
        files[n] = f
    need('Result' in files,c)
    # Discard only fresh intermediate streams, once the new source hashes are exact.
    for suffix in ('txt','perm','frame'):
        Path('export',f'{c}.{suffix}.gz').unlink()
    note('SOURCE MATCH', c,len(files))
    return modules,files

def audit(text):
    for group in re.findall(r'depends on axioms: \[([^\]]*)\]',text):
        need(set(map(str.strip,group.split(',')))<=AXIOMS,group)
    return re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)

def batch(p,files):
    paths = [str(f) for f in files]
    need(len(paths)==len(set(paths)) and all(' ' not in f for f in paths), paths[0])
    note('start',paths[0],len(paths))
    p.stdin.write(' '.join(paths)+'\n')
    p.stdin.flush()
    seen, lines = set(), []
    for line in p.stdout:
        print(line,end='',flush=True)
        if line.startswith('CHECKED '):
            f=line.split()[1]
            need(f in paths and f not in seen,f)
            seen.add(f)
        elif line.startswith('BATCH '):
            need(seen==set(paths) and int(line.split()[1])==len(paths), paths[0],'batch coverage')
            return audit(''.join(lines))
        else:
            need(not line.startswith('RELOAD ') and 'error:' not in line, line)
            lines.append(line)
    raise RuntimeError((paths[0],p.wait()))

def expected(facts,names,exact=True):
    need(Counter(n for n,group in facts)==Counter(names),names,facts)
    for n,group in facts:
        need(not exact or set(map(str.strip,group.split(',')))==AXIOMS,n,group)

def case(p,c):
    modules, files = prepare(c)
    pending = dict(modules)
    done = set()
    while pending:
        # Siblings share an environment only if their dependencies agree exactly.
        n = next(n for n,deps in pending.items() if set(deps)<=done)
        deps = pending[n]
        names = [m for m,x in pending.items() if x==deps]
        names.sort(key=lambda name:not name.startswith('Action'))
        facts = batch(p,[files[m] for m in names])
        if 'Result' in names:
            expected(facts,[f'CF6753.Sparse.T{c}_10.win'])
        for m in names:
            done.add(m)
            del pending[m]
            if m.startswith('Part'):
                # The input was derived locally and checked above. Keep the compact witness.
                need(files[m].suffix=='.gz',m)
                files[m].unlink()
    need('Result' in done,c)
    expected_count = {'50000':165,'41000':567,'32000':1789,'31100':2043,
                      '22100':2094,'21110':1832,'11111':2036}
    need(len(done)==expected_count[c],c,'unexpected size')
    note('CASE PASS',c,len(done))
    return len(done)

def main(smoke):
    need(not Path('kernel').exists() and not Path('export').exists(),'use fresh directory')
    need(VERIFY_CONCRETE in ('0','1'),'CHECK_CONCRETE')
    if VERIFY_CONCRETE=='1':
        concrete.compile_check()
        concrete.sizes()
    workers = int(os.getenv('JOBS','4'))
    need(1<=workers<=32,'JOBS')
    ref = json.loads(Path('reference/counts.json').read_text())
    for c in CASES: need(counts(c)==ref[c],c,'counts')
    cmd = ['lean','--exitOnPanic','-t0',f'-j{workers}','-s65536','--run','Replay.lean',str(workers)]
    with sp.Popen(cmd,stdin=sp.PIPE,stdout=sp.PIPE,text=True) as p:
        try:
            total = case(p,CASES[0])
            checks = batch(p,[Path('tests/Mutations15.lean')])
            expected(checks,['CF6753.Sparse.T50000_10.Mutations.'+s for s in
                             ('scale','wrongHistogram','target','composition','code')],exact=False)
            facts = batch(p,[Path('LayerIn.lean')])
            expected(facts,['CF6753.Sparse.T50000_10.layer'])
            if not smoke:
                for c in CASES[1:]: total += case(p,c)
                for f in ('proofs/Through15.lean','FinalAudit.lean'):
                    facts = batch(p,[Path(f)])
                    expected(facts,['CF6753.Sparse.Horizon.'+s for s in ENDPOINTS])
                facts = batch(p,[Path('Bias15.lean')])
                expected(facts,['CF6753.PrivateCoin.'+s for s in ('spread15','strict15','all_biases','region15','projection15','hidden15','both15','exact_both','full_class','traces15','joint15','exact_triple','spectrum15','open_top15','open_bottom15')])
            p.stdin.write('SMOKE\n' if smoke else 'FINISH\n')
            p.stdin.close()
            end = p.stdout.read()
            need(p.wait()==0 and end.strip()==('PASS smoke only' if smoke else 'PASS strict replay'),end)
        finally:
            if p.poll() is None: p.terminate()
    need(total==(165 if smoke else 10526),total)
    note('PASS smoke only' if smoke else 'PASS all seven and final endpoints','certificate modules',total)

if __name__=='__main__':
    need(sys.argv[1:] in ([],['--smoke']),'usage: replay.py [--smoke]')
    main(bool(sys.argv[1:]))
