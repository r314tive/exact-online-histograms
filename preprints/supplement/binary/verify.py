"""One-command verification of both finite witnesses and sensitivity tests."""
import sys
import subprocess as sp
from pathlib import Path
root=Path(__file__).resolve().parent
if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use CPython 3.11 or later with assertions enabled.')
from hashlib import sha256
witnesses = {
    'lower/a1.json': '14f3ba8a5cd95fd022b565f0b465c3873ba9878f1e03534680feaff19daaeb32',
    'upper/opt-11.json': '354c9ee75a5deeffc357e14b44c3e5ce33798f0e0a37f6937c4d0e5a49175ef9',
    'upper/opt-20.json': '1f2aefb858cccbdd079adddd170e790db4572c91ac53a9e31539b345a28b435a',
}
for f,digest in witnesses.items():
    if sha256((root/f).read_bytes()).hexdigest()!=digest:raise ValueError(f)
print("PASS three reference digests",flush=True)
for command in (
    ['checks/lower.py'],
    ['lower/vector.py','lower/a1.json','.1607242531844289'],
    ['checks/check.py'],
    ['checks/ranks.py'],
    ['checks/thresholds.py'],
    ['checks/walsh.py'],
    ['checks/signed.py'],
    ['checks/negatives.py'],
    ['checks/gaps.py'],
    ['checks/equivalent.py'],

    ['upper/check.py'],
    ['upper/controls.py']):
    print('checking',*command,flush=True)
    sp.run([sys.executable,'-IBS',*command],check=True,cwd=root)
print('PASS binary bounds')
