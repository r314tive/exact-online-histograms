"""Check the shared transition and prescribed branch papers with exact arithmetic."""
from pathlib import Path
from hashlib import sha256
from time import monotonic
import argparse, json, platform, subprocess, sys

if sys.version_info < (3, 11) or not __debug__:
    raise SystemExit('Use Python 3.11 or newer, with assertions enabled.')

here=Path(__file__).resolve().parent
root=here.parents[1]
common='unrestricted/common/'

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

cases=[
    ('static187',187,'464853f14fa4e529ccb281654b513a308be0404a65ce397a6993eadab6d60206'),
    ('smooth14',187,'4c8867b453946d9e2832431e1e7ef4e0b201ce3103d81c44b557d53f48ef2138'),
    ('smooth18',187,'60264496a25cc33fc63da1cd052a35646faf1f215394312af03bacffd24e2a6a'),
    ('short187',187,'d459aa632181057c1c361873ac0b4f688e25293eb90bfc4ca846b95e4953a402'),
    ('middle188',188,'322f3c02563a1b23a8884bd4dcd8b65e07acdf2cf19745dd07ecbaa76bee8ec9'),
    ('middle189',189,'38c573e6c2dd4ad2ff8c975f519776e525401ffbf0b6ca2862b89ce536dc4bf3'),
    ('pure188',188,'3b8cce89bea954d7f8dc8871d4e8cd1ed79341c8f88b0fa91d99f93c9e4ce28d'),
    ('pure189',189,'d2b44ee41441a3f537b89f697a1df67e3b38806d7416d271514405aec8c0a377'),
    ('wide190',190,'71fd3a1d2ba6df445426caf4d82979f84575fc981e678c9b92e83dab47a9c9aa'),
    ('uniform190',190,'ffa3488469ae5f4c0a390b2c0579c9c59d3192ae8d87789a201d60d6706a3997'),
    ('separated190',190,'e0b8182b5a862a98c36ac60af9353184cba6c1a6812417a779b3bed1d4a1a140'),
    ('choicefree',191,'59865444202d6398b0d10102d30a4813a306c783b351e33fc49de687eed3783f'),
    ('choice190',190,'1067f7432011fee1bf8de07484ea038bcbcf5dfd1610a4356515537c652c64d4'),
    ('choice191',191,'adc1b8768e168848f390d9fe7a332447ff558bb3ef152a106d8fb2c4a64b066b'),
    ('choice194',194,'26e01f2a7e23997680ca87318d8b7f1fdaeac002c1d81de39d45db258a6d8b60'),
]

def examples(quick):
    for key,n,expected in cases:
        if quick and key not in ('short187','wide190','choice191'): continue
        if key.startswith('choice'):
            target=key[len('choice'):]
            args=[common+'choice.py',common+'single.json']
            if target!='free':args+=['--prescribed',target]
            args+=['--emit','0']
        else:
            args=[common+'tables.py','--emit',key,'1/10,1/5,3/10,2/5','1/13,2/13,3/13,7/13']
        raw=call(*args,capture=True)
        assert list(map(len,json.loads(raw)['layers']))==[126,179,n]
        assert sha256(raw).hexdigest()==expected,(key,sha256(raw).hexdigest())
        print('PASS example',key,n,expected,flush=True)

suites="""
common/budget
read187/blind
read190/budget
common/tables
common/moment
common/triangle
common/controls
cold187/audit
reviewstatic/static-budget
blind189/count
slicebuild/q_tv
slicebuild/support smooth14
frontier-read/geometry
coldcurve/extrema
common/one_good
common/spread
common/choice unrestricted/common/single.json
slicebuild/verify smooth14 smooth18
read14/witness
read14/face
slicelower/verify-pure
read190/support
reviewstatic/static-facts
static186/check
common/sensitivity_check
search186/verify uniform190
search186/structure
search186/short_tests
search186/validate_uniform
search186/fixed_strong
colduniform/check
frontier-read/readcheck
frontier-read/laws
frontier-read/histories
coldcurve/frozen
coldcurve/normalized
coldcurve/opencheck
coldcurve/histories
coldcurve/slopes
common/curve
common/price_axes
read14/extra/width187
read14/extra/tables wide190 pure189 middle188 pure188 middle189 short187
slicelower/verify-pure188
terminal-exact/additional search186/uniform190 search186/separated190
terminal-exact/short_test unrestricted/common/choice.py
terminal-exact/short_test unrestricted/search186/uniform.py
search186/verify separated190
coldcurve/lawcheck
blind189/verify
""".strip().splitlines()
exhaustive=["common/one_good","common/spread","search186/structure","search186/fixed_strong","common/curve"]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--inventory',action='store_true',help='check hashes and inventory only')
    opt.add_argument('--quick',action='store_true',help='small positive and negative checks')
    opt.add_argument('--all',action='store_true',help='complete replay of both papers (default)')
    args=parser.parse_args()
    t=monotonic()
    print('Python',platform.python_version(),platform.system(),platform.release(),
          platform.machine(),flush=True)
    inventory()
    if args.inventory:return
    assert len(set(suites))==len(suites)==50
    for cmd in suites[:7] if args.quick else suites:
        parts=cmd.split()
        if cmd in exhaustive:parts+=['--full']
        if parts[0]=='terminal-exact/short_test':parts+=['--all']
        audit(*parts)
    examples(args.quick)
    inventory()
    print('PASS common transitions','quick' if args.quick else 'full',
          'seconds',round(monotonic()-t,3),flush=True)

if __name__=='__main__':main()
