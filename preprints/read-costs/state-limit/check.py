"""Replay all finite witnesses and supporting checks. CPython 3.11+."""
from pathlib import Path
import hashlib
import json
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
CLOCK = ROOT / 'clock'
PROOF = ROOT / 'proof'
EXPECTED = {
    'small3': ((10,28,28), '1/5', 390),
    'small4': ((35,75,63), '3/35', 2940),
    'machine179': ((126,179,176), '17/252', 19530),
    'single181': ((126,181,171), '2/63', 19530),
    'weighted181': ((126,181,171), '2/63', 19530),
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def inventory():
    manifest = ROOT / 'SHA256SUMS'
    supplied = {}
    for entry in manifest.read_text('utf-8').splitlines():
        h, name = entry.split('  ',1)
        file = ROOT / name
        assert not file.is_symlink() and file.resolve().is_relative_to(ROOT)
        assert name not in supplied
        assert h == digest(file.read_bytes()), name
        supplied[name] = h
    files = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob('*')
             if f.is_file() and f != manifest}
    assert set(supplied)==files, sorted(files ^ set(supplied))
    print('PASS inventory', len(supplied), 'files', flush=True)


def child(cwd, *args, show=True):
    print('running', *args, flush=True)
    data = subprocess.check_output([sys.executable,'-IBS',*args], cwd=cwd)
    if show:
        print(data.decode('utf-8'), end='', flush=True)
    return data


def upper():
    for name in EXPECTED:
        command = (('small/machine.py',name[-1]) if name.startswith('small')
                   else (name+'.py',))
        raw = child(CLOCK, *command, show=False)
        assert raw == (CLOCK/(name+'.json')).read_bytes(), name
        print('PASS regenerated',name,digest(raw),flush=True)
    child(CLOCK,'localcheck.py')
    for name,(sizes,loss,stops) in EXPECTED.items():
        k=json.loads((CLOCK/(name+'.json')).read_bytes())['k']
        assert stops == sizes[0]*(k+k*k+k**3)
        out = child(CLOCK,'challenge.py',name+'.json').decode().splitlines()
        assert out == [
            f'PASS exact response and minimum reads for {sizes[0]*k**3} terminal inputs and all stops',
            f'layers {sizes} maximum width {max(sizes)}',
            f'maximum preparation deficits 0 0 {loss} worst cumulative {loss}']
    out = child(CLOCK,'backward.py',*(n+'.json' for n in EXPECTED)).decode().splitlines()
    assert len(out) == 1+2*len(EXPECTED)
    for i,(name,(sizes,loss,stops)) in enumerate(EXPECTED.items()):
        f,h,data = out[2*i+1].split(' ',2)
        assert f==name+'.json' and h==digest((CLOCK/f).read_bytes())
        d=json.loads(data)
        assert d['stops']==stops and tuple(d['widths'])==tuple(d['reached'])==sizes
        assert d['maximum']==max(sizes) and d['worst_sum']==loss
        assert out[2*i+2].startswith('negative controls rejected')
    child(CLOCK,'order.py')
    print('PASS all five rational machines and preparation checks',flush=True)


def lower():
    for f in ('inequalities','projection','probes','robust','rectangle_check',
              'robust_cover','profile_rank','profile_compare','equality'):
        child(PROOF, f+'.py')
    print('PASS finite checks for the lower bounds',flush=True)


def main():
    if not __debug__ or sys.version_info<(3,11):
        raise SystemExit('Use CPython 3.11 or later with assertions enabled')
    if sys.argv[1:] not in ([],['--upper'],['--lower'],['--inventory']):
        raise SystemExit('Usage: python3 -IBS check.py [--inventory | --upper | --lower]')
    print(platform.platform(), platform.machine(), platform.python_version(), flush=True)
    start=time.monotonic()
    inventory()
    if not sys.argv[1:] or sys.argv[1:] == ['--upper']:
        upper()
    if not sys.argv[1:] or sys.argv[1:] == ['--lower']:
        lower()
    print('PASS', sys.argv[1:] or 'complete supplement', round(time.monotonic()-start,1),'seconds')


if __name__ == '__main__':
    main()
