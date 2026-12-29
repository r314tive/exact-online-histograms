"""Verify the shipped input tree before checking. Does not authenticate its publisher."""
import hashlib
import os
from pathlib import Path
import sys

# These directories are outside the distribution. None is added to the Python
# import path by the checks. The Lean scripts refuse to reuse their build tree.
GENERATED={'.lake','.git','bound-build','concrete-build','lib','kernel','export'}
MODES=([],['--smoke'],['--concrete'],['--bounds'],['--math'])

def inventory():
    def failed(err):
        raise err
    for folder,dirs,files in os.walk('.',onerror=failed):
        base=Path(folder)
        if base==Path('.'):
            dirs[:]=[d for d in dirs if d not in GENERATED]
        for d in dirs:
            if d=='__pycache__' or (base/d).is_symlink():
                raise ValueError(f'not a clean input tree: {base/d}')
        for f in files:
            p=base/f
            if p.is_symlink() or not p.is_file():
                raise ValueError(f'not a regular file: {p}')
            if p==Path('SHA256SUMS') or f=='.DS_Store' or p.suffix=='.log':
                continue
            yield p

def verify():
    if not __debug__ or sys.version_info<(3,11):
        raise SystemExit('Use Python 3.11 or later with assertions enabled')
    if sys.argv[1:] not in MODES:
        raise SystemExit('unexpected verification mode')
    seen=set()
    for line in Path('SHA256SUMS').read_text(encoding='ascii').splitlines():
        h,s=line.split('  ',1)
        p=Path(s)
        if p in seen or '..' in p.parts or p.is_absolute() or p.is_symlink() or p.resolve()!=Path.cwd()/p:
            raise ValueError(f'unexpected path {p}')
        with p.open('rb') as f:
            if hashlib.file_digest(f,'sha256').hexdigest()!=h:raise ValueError(f'changed {p}')
        seen.add(p)
    actual=set(inventory())
    if actual!=seen:
        raise ValueError(f'manifest does not match the input tree: {sorted(actual ^ seen)[:10]}')
    required={Path(x) for x in ('Replay.lean','FinalAudit.lean','proofs/Through15.lean',
        'proofs/Attainment.lean','CF6753/Model.lean','core.inc','replay.py','splitcheck.py',
        'BatchGroups.lean','Tagged.lean','check.sh','lake-manifest.json','reference/source50000.json')}
    if sys.argv[1:]==['--concrete']:
        required.update(Path('tools',p) for p in ('concrete.py','verify.cpp','permcheck.inc'))
    if sys.argv[1:]==['--math']:
        required.update(Path('Bounds',p) for p in ('independent.py','joint.py','symmetry.py','layers.py',
                         'gap.py','onset.py','prices-48.txt','cover-48.txt','Probes.lean'))
        required.update((Path('check-math.py'),Path('reference/counts.json')))
    if sys.argv[1:]==['--bounds']:
        required.update(Path('Bounds',p) for p in ('StateCount.lean','Audit.lean','GuardTests.lean','Joint.lean',
                         'tight/pack.py','tight/pivots14.txt','tight/pivots15.txt','tight/synthesize.py'))
    if len(sys.argv)==1:
        required.update(Path('reference',f'source{c}.json')
                        for c in ('22100','21110','11111','31100','32000','41000'))
    if not required<=seen:raise ValueError(f'incomplete list {required-seen}')
    print('PASS',len(seen),'input files')
if __name__=='__main__':verify()
