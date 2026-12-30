"""Replay the rational response-cost certificates and examples, offline."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import argparse, json, platform, subprocess, sys

if sys.version_info < (3, 11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')

here=Path(__file__).resolve().parent
root=here.parents[1]
common='unrestricted/variation/'

def call(*args, capture=False):
    return subprocess.run([sys.executable,'-uIBS',*args],cwd=root,
                          stdout=subprocess.PIPE if capture else None,
                          check=True).stdout

def inventory():
    call('run.py','--inventory')

def audit(name,*args):
    print('Running',name,*args,flush=True)
    t=monotonic()
    call(common+name+'.py',*args)
    print('PASS job',name,*args,'seconds',round(monotonic()-t,3),flush=True)

def examples():
    d=common+'certificates/'
    for label,price in [('edge6',6),('three11',11),('fourteen',20)]:
        data=call(common+'envelope.py',d+label+'.json','--certificate',capture=True)
        assert data==(root/d/(label+'-proof.json')).read_bytes()
        raw=call(common+'envelope.py',d+label+'.json','--check',d+label+'-proof.json',capture=True)
        assert json.loads(raw)['price']==price
        print('PASS regenerate',label,price,sha256(data).hexdigest(),flush=True)
    for script,label,width,expected in [
        ('machines','edge6',194,'497a7df0c9d3ab40236c3672882fb73f803c54fee2a2452400903862d0806bd9'),
        ('machines','three11',192,'c4b4292ba76f4f1e44720357042f787e1a0b4eb3088e83609eb6b38532f99be4'),
        ('machines','fourteen',191,'f1b7e675c351ed17a6ba65a85c48bdce8931a0aa5b013181457ed56e5899a5f7'),
        ('stable','edge6',194,'c0b9ecae3b03ab1305b75d97e5013c7ed8dbef14e14ba6c56553f58124c6e900'),
        ('stable','three11',192,'ef1dd2be7f59bae3d4555b4b5f182c7e6261e9331318d649a702017ab3c71c5a'),
        ('stable','fourteen',191,'38840581c67cf14038d30f1e62806a73a6ddad164bc3f23d4592c87b62847ed0'),
    ]:
        data=call(common+script+'.py',d+label+'.json','--check',d+label+'-proof.json','--emit','1',capture=True)
        assert list(map(len,json.loads(data)['layers']))==[126,179,width]
        assert sha256(data).hexdigest()==expected
        print('PASS example',script,label,width,expected,flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory',action='store_true',help='check hashes and inventory only')
    opt.add_argument('--quick',action='store_true',help='check price certificates and the printed examples')
    opt.add_argument('--all',action='store_true',help='all finite proof checks and stress tests (default)')
    opt.add_argument('--extended',action='store_true',help='also regenerate alternative proof and decode the full stress set')
    args=parser.parse_args()
    t=monotonic()
    print('Python',platform.python_version(),platform.system(),platform.release(),
          platform.machine(),flush=True)
    inventory()
    if args.inventory:return
    for name in ('check','information','adaptive','slopes','test_envelope','directions','controls'):
        audit(name)
    if args.quick:
        audit('fixtures')
    else:
        for name in ('premises','affine','pair/certificate','open_caps'):
            audit(name)
        audit('finite/projection','--normal')
        for name in ('finite/audit','finite/generate','eleven'):
            audit(name)
        if args.extended:audit('eleven','--solve')
        audit('stress','--long')
        audit('fixtures','--models')
        audit('regular_test',*(['--all'] if args.extended else []))
    examples()
    inventory()
    print('PASS response costs','quick' if args.quick else 'extended' if args.extended else 'full',
          'seconds',round(monotonic()-t,3),flush=True)

if __name__=='__main__':main()
