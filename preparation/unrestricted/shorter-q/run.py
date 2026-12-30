"""Reproduce the slice-cost supplement. All jobs use exact arithmetic."""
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
slicelower/lower
slicelower/signed
slicelower/stress
double188/olocal
double188/dlocal
double188/pivot
double188/incidence
collapse187/cross
shorter-q/spread
rank187/lp
read-one/floor
shorter-q/arc --all
limit188/arc --all
limit189/arc --all
read-wide8/family
read-root8/premises
shorter-q/refined
critic-complete/witness
row-audit/check
budget-rows/geometry
budget-rows/check
shorter-q/coarsen --all
shorter-q/inspect_tables --check all
shorter-q/choose --all
shorter-q/formulae
shorter-q/extension
shorter-q/mutate
shorter-q/extremes
shorter-q/radical
shorter-q/contact
shorter-q/absent
shorter-q/compress
shorter-q/projections
edits-paper/check_extra
edits-paper/check_masks
edits-paper/counterexample
blind-d/check
blind-r/premises
blind-r/shapes
blind187q/check
blind187q/edges
blind187q/finite
rank187/premises
rank187/shapes
rankfront/front_audit
ranklast/independent-three-halves
ranklast/spread-three-halves
joint187/lower
joint188/lower
joint189/lower
joint21/frontier-lower
read-joint89/cycle
plateau/dual
plateau/endpoint
plateau/segment
plateau/exact-q
limit188/lower
limit189/lower
wide188/physical
wide188/strict
wide188/arc --all
read-wide8/shapes188
read-wide8/lower
read-wide8/witness
read-limit89/lower
read-limit89/minima
read-limit89/family
read-limit89/exact-q
flat189/lower
flat189/upper
cap188/identities
cap188/empty
cap188/endpoints
cap188/arc
cap188/curve
critic-sensitivity/local_rows
critic-sensitivity/algebra
read-root8/rank
read-root8/long
read-root8/signs-long
read-root8/full
read-root8/signs-full
read-root8/thirdcheck
next-root8/verify
critic-f/verify_example
critic-f/check
beyond-t/proof
beyond-t/replay
beyond-t/active4
blind-halve/finite
blind-halve/scalars
review-fiveeighths/arithmetic
critic-complete/audit . --machine ../exact/data/machine179.json --exports
critic-complete/transfer .
critic-complete/selector
review-unified/bridge
review-unified/supports
review-unified/compare
blind-ceiling/rankcheck
""".strip().splitlines()
quick="""
shorter-q/coarsen
budget-rows/geometry
slicelower/lower
double188/pivot
shorter-q/spread
shorter-q/refined
read-root8/premises
shorter-q/formulae
shorter-q/extremes
shorter-q/mutate
""".strip().splitlines()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group()
    g.add_argument('--quick', action='store_true',help='run ten selected checks')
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
        run(name+'.py',*params)
        print('PASS job',q,'seconds',round(monotonic()-t,3),flush=True)
    inventory()
    print('PASS supplement',len(suite),'jobs in',round(monotonic()-t0,3),'seconds')
if __name__=='__main__':main()
