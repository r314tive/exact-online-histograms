"""Replay all proof supplements using Python alone. No solver, downloads or writes."""
import hashlib
from pathlib import Path
import subprocess
import sys
import os

root=Path(__file__).resolve().parent
def check_manifest():
    manifest=root/'SHA256SUMS'
    if not manifest.exists():
        return
    lines=manifest.read_text().splitlines()
    for line in lines:
        expected,path=line.split('  ',1)
        if hashlib.sha256((root/path).read_bytes()).hexdigest()!=expected:
            raise RuntimeError(f'file digest mismatch {path}')
    print('PASS archive manifest',len(lines),flush=True)

def check(program,log):
    env={k:v for k,v in os.environ.items() if not k.startswith('PYTHON')}
    proc=subprocess.run([sys.executable,'-BS',program],capture_output=True,env=env,cwd=root)
    if proc.returncode:
        raise RuntimeError(f'{program}\n{proc.stderr.decode()}')
    output=proc.stdout.decode().replace('\r\n','\n')
    if output!=(root/log).read_text():
        raise RuntimeError(f'{program} differs from {log}')
    print('PASS',program,flush=True)

check_manifest()
for program,log in [
        ('checks/five.py','expected/five.txt'),('checks/flow.py','expected/flow.txt'),
        ('checks/blocks.py','expected/blocks.txt'),('checks/residual.py','expected/residual.txt'),
        ('checks/finite.py','expected/finite.txt'),
        ('lp/verify.py','lp/results.tsv'),('lp/replay.py','lp/replay.tsv'),
        ('lp/compare.py','lp/comparison.tsv'),('lp/controls.py','expected/controls.txt'),
]:
    check(program,log)
print("PASS all nine checks")
