"""Offline replay of the certificates for Preparing a read in exact online sampling."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import argparse,platform,re,subprocess,sys

if sys.version_info<(3,11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')
home=Path(__file__).resolve().parent
def inventory():
    manifest=(home/'SHA256SUMS').read_text(encoding='ascii')
    listed=set()
    for line in manifest.splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  ([-a-zA-Z0-9_./]+)',line)
        assert m, line
        digest,name=m.groups()
        assert name not in listed and all(p not in ('','.','..') for p in name.split('/'))
        f=home/name
        assert f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(home)
        assert sha256(f.read_bytes()).hexdigest()==digest, 'modified '+name
        listed.add(name)
    actual=set()
    for f in home.rglob('*'):
        assert not f.is_symlink(), 'unexpected link '+f.name
        if not f.is_dir():actual.add(f.relative_to(home).as_posix())
    assert actual==listed|{'SHA256SUMS'}, (actual-listed-{'SHA256SUMS'},listed-actual)
    print('PASS inventory',len(listed),'members plus SHA256SUMS',flush=True)
def command(file,*args):
    return [sys.executable,'-uIBS',file,*args]
def run(file,*args):
    started=monotonic()
    print('Running',file,*args,flush=True)
    subprocess.run(command(file,*args),cwd=home,check=True)
    print('PASS',file,'seconds',round(monotonic()-started,2),flush=True)
def regenerate(file,target,*args):
    result=subprocess.run(command(file,*args),cwd=home,stdout=subprocess.PIPE,check=True)
    assert result.stdout==(home/target).read_bytes(), target
    print('PASS regeneration',target,sha256(result.stdout).hexdigest(),flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory',action='store_true',help='check hashes and inventory only')
    opt.add_argument('--quick',action='store_true',help='eight profiles, two small variants, principal certificates')
    opt.add_argument('--audit',action='store_true',help='only the independent audit scripts')
    a=parser.parse_args()
    start=monotonic()
    print('Python',platform.python_version(),platform.system(),platform.release(),platform.machine(),flush=True)
    inventory()
    if a.inventory:return
    if not a.audit:
        for item in ('review-checks/core1','review-checks/rank1','review-checks/rank2',
                     'exact/profiles','exact/ranks','exact/fixed','paper-review/packet',
                     'paper-review/candidate_check'):
            run(item+'.py')
        regenerate('constrained/candidate181.py','constrained/candidate181.json')
        regenerate('constrained/improve.py','constrained/better179.json')
        run('constrained/tables.py')
        run('paper-review/dual.py')
        regenerate('constrained/wide.py','constrained/horizon.json','--emit')
        run('constrained/product.py')
        run('constrained/section.py')
        run('constrained/section.py','--width','201')
        run('constrained/dominance.py')
        run('paper-review/section-audit.py')
        run('constrained/branch_rank.py')
        run('paper-review/label-audit.py')
        run('paper-review/route-audit.py')
        run('paper-review/family-price.py')
        run('constrained/separation.py')
        run('constrained/covers.py')
        run('paper-review/rank-certificate.py')
        run('constrained/routing.py')
        flag=['--quick'] if a.quick else []
        run('exact/all_profiles.py',*flag)
        run('exact/integer.py',*flag)
        run('exact/compact.py',*flag)
    if not a.quick:
        for item in ('independent/check','adversary/check','geometry-review/check','order-review/audit',
                     'order-review/signed','paper-review/finite','paper-review/independent_wide',
                     'constrained/face_check','paper-review/face_verify','paper-review/blind-rigidity',
                     'paper-review/blind-packet','paper-review/blind-optima','paper-review/law-audit',
                     'paper-review/mix-audit','paper-review/fixed-rank','paper-review/rank-strata',
                     'constrained/support_floor'):
            run(item+'.py')
    inventory()
    print('PASS offline replay',('audit' if a.audit else 'quick' if a.quick else 'full'),
          'seconds',round(monotonic()-start,2),flush=True)
if __name__=='__main__':main()
