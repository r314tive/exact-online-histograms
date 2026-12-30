"""Check the Mathlib imports of the additional proofs against the E/F roots.
By default inspect saved observations, or pass --live under lake env.
"""
from pathlib import Path
import runpy,re,subprocess,sys,zipfile,hashlib
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
REC=BASE/'evidence'
TARGET='1bda89f200c386bf083e12927d66b827c18af9451e3bf77af069a21348fb2af9'

def check(live=False):
    if not __debug__:raise SystemExit('Enable assertions.')
    d=runpy.run_path(str(HERE/'run.py'))
    with d['ZIP'].open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==d['EF']
    with zipfile.ZipFile(d['ZIP']) as z:
        roots=re.findall(r'^\s+(Mathlib\.[.\w]+)',z.read('dependencies.sh').decode(),re.M)
    assert len(roots)==len(set(roots))==19
    raw=(REC/'joint-closure.log').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==TARGET
    expected=raw.decode('utf-8').splitlines()
    modules=set(expected)
    assert len(expected)==len(modules)==2184 and set(roots)<=modules
    base={s for s in modules if s.split('.')[0] in ('Init','Lean','Std')}
    libraries=modules-base
    assert len(libraries)==912 and sum(s.startswith('Mathlib.') for s in modules)==678
    assert 'Mathlib.Tactic.Positivity' not in modules
    def direct(files):
        return {s for body in files for s in re.findall(r'^import (Mathlib\.[.\w]+)$',body.decode('utf-8'),re.M)}
    extra=direct(d['inputs']().values())
    bits=direct(f.read_bytes() for f in (BASE/'bits').glob('*.lean'))
    assert len(extra)==5 and extra<=set(roots)
    assert len(bits)==8 and bits-set(roots)=={'Mathlib.Data.Fintype.Pi','Mathlib.Algebra.Order.Ring.Int'}
    assert bits<=modules
    print('PASS 19 published cache roots, 2184 compiled modules, 912 package modules including 678 Mathlib')
    print('PASS joint and transport direct Mathlib imports are covered')
    if live:
        cmd=['lean','-t0','--run',str(HERE/'DependencyClosure.lean'),*roots]
        run=subprocess.run(cmd,capture_output=True,check=True)
        actual=run.stdout.decode('utf-8').splitlines()
        assert len(actual)==len(modules) and set(actual)==modules and not run.stderr
        print('PASS live Lean import closure equals the saved set')

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--live']):raise SystemExit('Use python3 -IBS joint/closure.py [--live]')
    check(len(sys.argv)>1)
