"""Verify the shipped input tree before checking. Does not authenticate its publisher."""
import hashlib
import os
from pathlib import Path
import sys

# These directories are outside the distribution. None is added to the Python
# import path by the checks. The Lean scripts refuse to reuse their build tree.
GENERATED={'.lake','.git','bound-build','concrete-build','lib','kernel','export'}
MODES=([],['--smoke'],['--concrete'])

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
    if len(sys.argv)==1:
        required.update(Path('reference',f'source{c}.json')
                        for c in ('22100','21110','11111','31100','32000','41000'))
    required.update(Path(p) for p in ('OrbitCost.lean','PrivateCoin.lean','Bias15.lean','LocalAudit.lean',
                     'TwoRows.lean','ObservedSplit.lean','Overlap.lean','tests/check_local.py','codec/repack.py','tests/check_orbits.py','codec/unmix.py','codec/mixed.py',
                     'codec/verified.json','codec/audit_new.py','codec/squares.py','codec/square-summary.json',
                     'Redirect.lean','Excess.lean','ObservableLaw.lean','Peak.lean','Shadow.lean','Capacity.lean',
                     'Refill.lean','Bridge.lean','Splice.lean','ShadowRange.lean','Rectangle.lean','LayerIn.lean'))
    required.update(Path(p) for p in ('OrbitCost.lean','TwoRows.lean','ObservedSplit.lean','Overlap.lean','PrivateCoin.lean','Redirect.lean','ObservableLaw.lean','Excess.lean','Peak.lean','Shadow.lean','PairTrace.lean','Capacity.lean','Refill.lean','Bridge.lean','Splice.lean','ShadowRange.lean','Rectangle.lean','EveryClass.lean','Mixture.lean','TailBound.lean','GridGap.lean','LowerGap.lean','Digit.lean','Phase.lean','PhaseStep.lean','Tags.lean','Tail.lean','Window.lean','Endpoint.lean','Spectrum.lean','FinitePhase.lean','Truncate.lean','FullSpectrum.lean','StateTrade.lean','Anchors.lean','Bounds/Separation.lean','WitnessLength.lean','TailCost.lean','TailEntry.lean','Barrier.lean','Levels.lean','SplitMark.lean','Bounds/Testing.lean','Bounds/Joint.lean','Bounds/Shift.lean','Localized.lean','Footprint.lean','NewMass.lean','Events.lean','Quiet10.lean','Quiet11.lean','Quiet12.lean','Quiet13.lean','Quiet14.lean','Body.lean','Early.lean','FirstCost.lean','LevelsAudit.lean','LayerIn.lean','LocalAudit.lean','Bias15.lean','extra.inc','check-levels.sh','tests/check_levels.py','tests/check_transport.py','codec/d15v3.py','codec/transport.py','codec/transport.json','codec/q2.json','Bounds/quiet.py','Bounds/events.py','Bounds/tight/pack.py','Bounds/tight/pivots15.txt','Bounds/tight/matrix.py','Bounds/tight/synthesize.py','Bounds/tight/prove.py'))
    for c in ('50000','22100','21110','11111','31100','32000','41000'):
        required.update((Path(f'codec/data/{c}.d15v3'),Path(f'codec/counts/{c}.json')))
    required.update(Path(p) for p in ('Bounds/generate.py', 'README.md', 'FORMAT.md', 'PREVIOUS.md', 'RIGHTS.md', 'MIT.txt', 'check-notes.py', 'check-compression.py', 'note/private-weights.tex', 'note/hidden-intervals.tex', 'tests/notes/peaks.py', 'tests/notes/controllers.py', 'tests/notes/compact.py', 'tests/notes/directions.py', 'tests/notes/early.py', 'tests/notes/early.c', 'tests/notes/thresholds.py'))
    if not required<=seen:raise ValueError(f'incomplete list {required-seen}')
    print('PASS',len(seen),'input files')
if __name__=='__main__':verify()
