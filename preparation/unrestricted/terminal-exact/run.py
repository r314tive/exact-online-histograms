"""Verify the exact-width proof inputs, four affine tables and sample outputs."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import argparse, json, platform, subprocess, sys

if sys.version_info < (3, 11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')

here=Path(__file__).resolve().parent
root=here.parents[1]
common='unrestricted/terminal-exact/'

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
    bary='1/4,1/4,1/4,1/4'
    cases=[
        ('1,0,0,0',185,'1a35b50c63fb046837e51380621668eb7fcdbb3dbb7406d74442a065e1609c7a'),
        ('0,1/2,0,1/2',185,'2eb9c61a5020de556f2fa46f12e945638eb7ad41d12f465a785c1d0e52c40720'),
        ('0,1/4,3/4,0',186,'b9285cda5192c672aa57d4bb0222946be16a2aa69be1e7377cc1d4d0f9d8252a'),
        (bary,186,'e93881c99dbe4054641aba09d90e3a199b53bd35d1567f0912b26860ef637e08')
    ]
    for p,n,expected in cases:
        args=['--emit',p,bary]
        raw=call(common+'witness.py',*args,capture=True)
        assert list(map(len,json.loads(raw)['layers']))==[126,179,n]
        assert sha256(raw).hexdigest()==expected
        alt=call('unrestricted/refute180/step186/emit.py',*args,capture=True)
        assert alt==raw
        print('PASS example',p,n,expected,flush=True)
    alt=call('unrestricted/refute180/step186/emit.py','--static','--emit',bary,bary,capture=True)
    assert sha256(alt).hexdigest()=='7f0f02c75da2e1a3ceeb128e7dd903e87ca7b5e2b47a91052d453cf0ec295f54'
    print('PASS example static',187,sha256(alt).hexdigest(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory',action='store_true',help='check hashes and inventory only')
    opt.add_argument('--quick',action='store_true',help='small positive and negative checks')
    opt.add_argument('--all',action='store_true',help='all proof checks for this revision (default)')
    opt.add_argument('--extended',action='store_true',help='also run the earlier lower-bound and upper-bound cross-checks')
    args=parser.parse_args()
    t=monotonic()
    print('Python',platform.python_version(),platform.system(),platform.release(),
          platform.machine(),flush=True)
    inventory()
    if args.inventory:return
    audit('readwe02/peel')
    audit('terminal-exact/triangle')
    audit('proof186/check')
    audit('tightlower/centres')
    audit('refute180/step186/structure')
    audit('terminal-exact/controls')
    if not args.quick:
        for name in (
            'readwe02/audit','readwe02/recode','readwe02/fixed','readwe02/switches',
            'blind185/verify185','tightlower/stress','merge148/obstruction',
            'profile_lower','pure-review/witness','terminal-exact/integers',
            'terminal-exact/witness','blindterminal/symbolic','blindterminal/generator',
            'refute180/step186/prescribed','terminal-exact/published'):
            audit(name)
        if args.extended:
            for name in (
                'pure-review/verify','critique148/check','critique30/audit','flex-review/lower',
                'refute180/next/check','refute180/step186/check'):
                audit(name)
            audit('refute180/step186/emit','--test')
    examples()
    inventory()
    print('PASS exact widths','quick' if args.quick else 'extended' if args.extended else 'full',
          'seconds',round(monotonic()-t,3),flush=True)

if __name__=='__main__':main()
