"""Reproduce the price-frontier supplement. All jobs use exact arithmetic."""
from pathlib import Path
from time import monotonic
import argparse, subprocess, platform, sys

if sys.version_info < (3,11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')
u=Path(__file__).resolve().parents[1]
def run(*args):
    subprocess.run([sys.executable,'-uIBS',*args],cwd=u,check=True)
def inventory():
    run('../run.py','--inventory')

jobs="""
stop-seven/high
away-three/face
ref-plateau-full/enumerate
ref-plateau-full/scalars
ref-rank-near/finite
ref-rank-near/rank
ref-rank-near/replay
ref-rank-near/rank@plateau --plateau
ref-rank-near/replay@plateau --plateau
stop-seven/balance
stop-seven/newton6 . --machine ../exact/data/machine179.json --exports
stop-seven/check
stop-seven/check@zero beyond-t/k6-x4.json.gz 10253/1000
stop-seven/complete --all
beta19/face
beta19/audit
beta19/replay19 end 61/6
moving21/family
moving21/audit
moving21/independent
stop-seven/pencil
stop-seven/edges
stop-seven/checksplit
stop-seven/checksplit@middle stop-seven/split-16-3.json.gz 16/3
stop-seven/checksplit@last stop-seven/split-17-3.json.gz 17/3
stop-seven/checkcap
stop-seven/checkcap@first confined188/full-low.json.gz 4
stop-seven/checkcap@short confined188/short-low.json.gz 126/17
stop-seven/checkaway bound21/direct-85-11.json.gz 85/11
stop-seven/checkaway@middle bound21/direct-25-3.json.gz 25/3
stop-seven/checkaway@last bound21/d12.json.gz 12
stop-seven/check19
stop-seven/check19@first family 13
stop-seven/check19@middle family 105/8
stop-seven/budget --all
stop-seven/products --all
moving19/face
moving19/block
moving19/audit
moving19/verify moving19/two.json.gz --two
ref-rank187/three/verify
stop-seven/extend
stop-seven/retain --all
ref-displaced/spectrum/support_proof
ref-displaced/spectrum/pairs --full
ref-four/one_word
ref-four/direct_upper
ref-rank187/query/check
ref-bits/recheck
ref-bits/affine
ref-bits/packing
ref-bits/rational
ref-upper-degree/upper
ref-upper-degree/replay
stop-seven/coins
stop-seven/closed --all
stop-seven/queries --all
stop-seven/blocks --all
stop-seven/chebyshev
stop-seven/samples
stop-seven/mutations
""".strip().splitlines()
quick="""
stop-seven/high
ref-plateau-full/enumerate
ref-plateau-full/scalars
stop-seven/balance
beta19/face
moving19/face
stop-seven/extend
ref-four/one_word
ref-bits/affine
ref-upper-degree/upper
stop-seven/chebyshev
""".strip().splitlines()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group()
    g.add_argument('--quick', action='store_true',help='run selected checks')
    g.add_argument('--inventory',action='store_true',help='only compare file names and SHA256SUMS')
    g.add_argument('--list',action='store_true',help='show the exact full suite')
    g.add_argument('--only',metavar='NAME',nargs='+',help='run the full checks for these names')
    args=parser.parse_args()
    inventory()
    if args.inventory:return
    d={q.split()[0]:q for q in jobs}
    assert len(d)==len(jobs)
    if args.list:
        for q in jobs:print(q)
        return
    if args.only:
        unknown=set(args.only)-set(d)
        if unknown:parser.error('unknown names '+repr(sorted(unknown)))
        suite=[d[k] for k in args.only]
    else:suite=quick if args.quick else jobs
    print('Python',platform.python_version(),platform.system(),platform.release(),platform.machine(),flush=True)
    t0=monotonic()
    for q in suite:
        t=monotonic()
        name,*params=q.split()
        print('Running',q,flush=True)
        run(name.split('@')[0]+'.py',*params)
        print('PASS job',q,'seconds',round(monotonic()-t,3),flush=True)
    inventory()
    print('PASS supplement',len(suite),'jobs in',round(monotonic()-t0,3),'seconds')
if __name__=='__main__':main()
