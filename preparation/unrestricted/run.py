"""Replay the exact certificates for the terminal memory addendum."""
from hashlib import sha256
from pathlib import Path
from time import monotonic
import argparse, json, platform, subprocess, sys

if sys.version_info < (3, 11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')

here = Path(__file__).resolve().parent
root = here.parent
center = '1/4,1/4,1/4,1/4'

def call(*args, capture=False):
    return subprocess.run([sys.executable, '-uIBS', *args], cwd=root,
                          stdout=subprocess.PIPE if capture else None,
                          check=True).stdout

def inventory():
    call('run.py', '--inventory')

def audit(name, *args):
    print('Running', name, *args, flush=True)
    t = monotonic()
    call('unrestricted/' + name + '.py', *args)
    print('PASS job', name, *args, 'seconds', round(monotonic() - t, 3), flush=True)

def example(p, q, size, *args):
    data = call('unrestricted/family.py', *args, '--emit', p, q, capture=True)
    machine = json.loads(data)
    assert list(map(len, machine['layers'])) == [126, 179, size]
    assert machine['k'] == 5
    if p == q == center and not args:
        assert data == (here / 'critique30/affine191.json').read_bytes()
    print('PASS example', p, q, *args, size, sha256(data).hexdigest(), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory', action='store_true', help='check the full manifest only')
    opt.add_argument('--quick', action='store_true', help='core bounds, families and examples')
    opt.add_argument('--all', action='store_true', help='also run independent audits and generation checks (default)')
    args = parser.parse_args()
    t = monotonic()
    print('Python', platform.python_version(), platform.system(),
          platform.release(), platform.machine(), flush=True)
    inventory()
    if args.inventory:
        return
    for name in ('merge148/more/check183', 'profile_lower', 'merge148/obstruction',
                 'critique30/verify', 'critique30/fixed', 'pure-review/witness', 'merge148/joint',
                 'static191/verify', 'static191/lower', 'routing_lower', 'vertex_routes', 'independent/witness'):
        audit(name)
    audit('audit_machine', 'critique30/affine191', 'critique30/star190',
          'critique30/path190', 'critique30/machine190', 'merge148/joint190', 'static191/static191',
          'static191/staticStar190', 'static191/staticPath190')
    example(center, center, 191)
    example('1/2,1/2,0,0', '1/2,1/3,1/9,1/18', 190)
    example('0,0,0,1', center, 193, '--width', '191', '--mask', '5')
    example('1/2,1/2,0,0', '1/2,1/3,1/9,1/18', 191, '--static')
    example('1/2,1/2,0,0', '1/2,1/3,1/9,1/18', 190, '--static', '--width', '190')
    example('0,0,0,1', center, 190, '--static', '--width', '190')
    if not args.quick:
        for name in ('pure-review/verify', 'critique148/check', 'critique30/audit',
                     'flex-review/lower', 'flex-review/construct', 'flex-review/verify194',
                     'flex-review/fixed194', 'verify194/check', 'critique30/replay',
                     'critique30/make191', 'critique30/endpoints', 'test_static',
                     'static191/generate', 'static191/endpoints', 'static191/starcheck',
                     'independent/more', 'independent/tables', 'independent/masks',
                     'ind183/independent', 'route-review/check', 'static-review/direct',
                     'static-review/graph', 'static-review/cycle'):
            audit(name)
        for tag in ('critique30/affine191', 'flex-review/affine194'):
            audit('test_family', tag)
        audit('family')
        assert call('unrestricted/route_generator.py', capture=True)==(here/'robust-routes.json').read_bytes()
        print('PASS regenerated robust-routes.json',flush=True)
    inventory()
    print('PASS terminal memory', 'quick' if args.quick else 'full',
          'seconds', round(monotonic() - t, 3), flush=True)

if __name__ == '__main__':
    main()
