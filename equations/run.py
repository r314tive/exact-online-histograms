"""Run all rational, finite-field and grid calculations with the standard library."""
from pathlib import Path
import subprocess,sys

if not __debug__: raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
proofs=[
    ('checks/certificate.py',),
    ('checks/constants.py',),
    ('checks/defect.py',),
    ('checks/gaps.py',),
    ('checks/grids.py',),
    ('checks/identities.py',),
    ('checks/mod13.py',),
    ('checks/pentagon.py',),
    ('checks/quadrics.py',),
    ('checks/quartic.py',),
    ('checks/quintic.py',),
    ('checks/strict.py',),
    ('orbits/all.py',),
    ('orbits/corners.py',),
    ('orbits/independent13.py',),
    ('orbits/verify.py',),
    ('subsets.py',),
]
cases=[('test_examples.py',),('test_examples.py','--large')]
sampling=[('sampling/signed.py',),('sampling/coefficients.py',)]

def main():
    args=sys.argv[1:]
    if args==['--arithmetic']: jobs=proofs
    elif args==['--examples']: jobs=cases
    elif args==['--sampling']: jobs=sampling
    elif args==[]: jobs=proofs+sampling+cases
    else: raise SystemExit('run.py [--arithmetic | --examples | --sampling]')
    for job in jobs:
        action=' '.join(job)
        print('BEGIN',action,flush=True)
        subprocess.run([sys.executable,'-uIBS',*job],cwd=here,check=True)
        print('PASS job',action,flush=True)
    print('PASS completed',len(jobs),'jobs',flush=True)

if __name__=='__main__':main()
