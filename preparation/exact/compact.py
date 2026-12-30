"""A second realization with one new terminal label per pair."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
import runpy,sys,json,platform,gc

if not __debug__: raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
orig=runpy.run_path(str(here/'all_profiles.py'))
wire=runpy.run_path(str(here.parent/'paper-review'/'finite.py'))
integer=runpy.run_path(str(here/'integer.py'))
def encode(bits,pairs):
    # Reuse the original input checks before applying the alternative exchange.
    if pairs: orig['spec']['build'](bits,pairs)
    return wire['one_extra_label'](orig['spec']['encode'](bits),pairs)
def one(mask,pairs):
    blob=encode(mask,pairs)
    size=(126,181+mask.bit_count(),171+len(pairs))
    p=(Q(0),Q(0),Q(2,63))
    assert orig['fwd']['validate'](orig['fwd']['decode'](blob.decode()))==(size,p,p[-1],15750)
    doc=orig['law']['load'](blob)
    rep=orig['rev']['verify'](doc)
    assert tuple(rep['reached'])==tuple(rep['widths'])==size
    assert (rep['worst_sum'],rep['stops'],rep['terminal'])==('2/63',19530,15750)
    actual,peaks,gaps,tested,counts=orig['law']['run'](doc)
    assert size==actual and tuple(peaks)==p
    r,mu=orig['verify_profile'](mask,pairs,gaps)
    edges=tuple(tuple(map(int,z)) for z in pairs)
    integer['validate'](integer['table'](doc),mask,edges)
    print('PASS mask',mask,'pairs',','.join(pairs) or '-','r',r,'widths',size,'mean',mu,'sha256',sha256(blob).hexdigest(),flush=True)
    return r
if __name__=='__main__':
    args=sys.argv[1:]
    if args and args[0].isdecimal():
        sys.stdout.buffer.write(encode(int(args[0]),tuple(args[1:])))
        raise SystemExit(0)
    if args not in ([],['--quick']):raise SystemExit('Usage: python3 -IBS compact.py [--quick | MASK [PAIR ...]]')
    print(platform.system(),platform.machine(),platform.python_version())
    cases=[(m,e) for m,e in orig['options']() if e]
    assert len(set(cases))==len(cases)==110
    if args:cases=[(3,('01',)),(31,('04','12'))]
    counts=Counter()
    for m,e in cases:
        counts[one(m,e)]+=1
        gc.collect()
    if not args:assert counts=={1:10,2:45,3:45,4:10}
    print('PASS',len(cases),'alternative tables with one additional terminal label per pair',sorted(counts.items()))
