"""Replay the rational switching-cost certificates and examples, offline."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import argparse, json, platform, subprocess, sys

if sys.version_info < (3, 11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')

here=Path(__file__).resolve().parent
root=here.parents[1]
common='unrestricted/addenda/'
unit='1/4,1/4,1/4,1/4'

def call(*args, capture=False):
    return subprocess.run([sys.executable,'-uIBS',*args],cwd=root,
                          stdout=subprocess.PIPE if capture else None,
                          check=True).stdout

def inventory():
    call('run.py','--inventory')

def audit(name,*args):
    print('Running',name,*args,flush=True)
    t=monotonic()
    call('unrestricted/'+name+'.py',*args)
    print('PASS job',name,*args,'seconds',round(monotonic()-t,3),flush=True)

def examples():
    def edge(r,*args):
        return call(common+'prices.py',common+'edge.json','--r',str(r),*args,capture=True)
    costs=[195,194,193,192,191,191,191,190]
    result=json.loads(edge(6))
    assert result['costs']==costs and result['width']==191 and result['triple']
    assert result['b']==7 and result['d']==4 and result['k']==2
    print('PASS three-point prices',costs,flush=True)
    for r,expected in [
        (0,'d27ba542ce057a01f774283ce0306e7a6274394b75ee3308dcd265212ee18aa2'),
        (6,'fc1867166a98a380efd8447a8f5ac230045d53f94b7c75648d796a711ee1113c'),
        (7,'e36a739d86f4f021bb7336ca1df68bff4dc99c12ab67a091f8e39572d1e1c1bc')]:
        data=edge(r,'--emit','1')
        assert list(map(len,json.loads(data)['layers']))==[126,179,costs[r]]
        assert sha256(data).hexdigest()==expected
        print('PASS edge example',r,costs[r],expected,flush=True)
    data=call(common+'separated.py','--emit',unit,unit,capture=True)
    assert data==(here.parent/'static-review/first/separated191.json').read_bytes()
    print('PASS separated barycenter',sha256(data).hexdigest(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory',action='store_true',help='check hashes and inventory only')
    opt.add_argument('--quick',action='store_true',help='core premises, labels and examples')
    opt.add_argument('--all',action='store_true',help='also run independent audits and constructions (default)')
    args=parser.parse_args()
    t=monotonic()
    print('Python',platform.python_version(),platform.system(),platform.release(),
          platform.machine(),flush=True)
    inventory()
    if args.inventory:
        return
    for name in ('addenda/recover_q','static-review/first/check191',
                 'route-review/subsets/subset_premises','addenda/witnesses','jump-attack/check_jump'):
        audit(name)
    examples()
    if not args.quick:
        for name in ('static-review/subsets/force','static-review/first/emit',
                     'addenda/separated','route-review/subsets/verify_subsets',
                     'route-review/subsets/construct','route-review/subsets/directions',
                     'route-attack/independent','route-attack/continuity/check',
                     'addenda/check_prices'):
            audit(name)
        for flags in [(),('--slim',),('--slim','--q4')]:
            audit('static-review/first/verify',*flags)
    inventory()
    print('PASS switching costs','quick' if args.quick else 'full',
          'seconds',round(monotonic()-t,3),flush=True)

if __name__=='__main__':
    main()
