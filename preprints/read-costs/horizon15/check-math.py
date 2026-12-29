"""Reproduce the finite calculations that accompany the formal development."""
from pathlib import Path
import subprocess as sp
import sys

root=Path(__file__).resolve().parent
if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use Python 3.11 or later with assertions enabled.')
sp.run([sys.executable,'-IBS','check-files.py','--math'],cwd=root,check=True)
for path,mark in (
    ('independent','PASS supplementary checks'),
    ('joint','PASS joint ranks'),
    ('layers','PASS two free-clock ranks'),
    ('symmetry','PASS CPU seconds'),
    ('gap','PASS worst excess > 1/10000'),
    ('onset','PASS positive excess at 48')):
    print('checking',path,flush=True)
    job=sp.run([sys.executable,'-IBS','Bounds/'+path+'.py'],cwd=root,stdout=sp.PIPE,text=True)
    print(job.stdout,end='',flush=True)
    if job.returncode!=0 or mark not in job.stdout:
        raise SystemExit(f'failed {path}, exit {job.returncode}')
print('PASS all accompanying finite calculations')
