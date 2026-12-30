"""Compare every affine optimum to machine179 from preprint D.

No nonuniform p can be a word-by-word improvement. Every q works with
uniform p. All calculations on full inputs use integer multiplicities.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from math import prod,factorial
from itertools import product
import runpy
if not __debug__:raise SystemExit('Use Python with assertions enabled')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'section.py'))
tables=env['tables']
def main():
    old=tables['table'](env['base']['law']['load']((here.parent/'exact/data/machine179.json').read_bytes()))
    counts=Counter()
    for (x,a,b),loss in old.items():
        w=x+(a,)
        n=5*factorial(5)//prod(factorial(x.count(i)) for i in range(5))
        if len(set(w))==4 and w.count(0)>=2:
            i=next(d for d in range(1,5) if d not in w)
            assert 336*loss==Q(w.count(0),3)*(10 if b==0 else 5)
            counts[i, 'zero' if not b else 'same' if b==i else 'other']+=n
        else:
            assert tables['center'](w,b)<=336*loss
            counts['fixed',tables['center'](w,b)<336*loss]+=n
    for i in range(1,5):
        assert [counts[i,k] for k in ('zero','same','other')]==[3300,3300,9900]
    assert counts['fixed',True]==7200 and counts.total()==5**8
    print('PASS thresholds: 4p_i+q_i <= 2 at b=0, p_i <= 3/8 at b=i, p_i <= 1/4 otherwise')
    print('PASS multiplicity 3300 per (i,b), 7200 fixed improvements')
    print('PASS exact loss of D on the moving support, no regression elsewhere')
    doc,axes,last=env['load'](197)
    bary=env['bary']
    unit=env['unit']
    for p,q,improved,worse in [
        (bary,bary,33600,0),
        (bary,unit(1),30300,0),
        (unit(2),unit(1),56700,16500),
        (unit(2),unit(2),56700,16500)]:
        actual=tables['table'](env['lift'](doc,axes,p,q))
        changes=Counter()
        for (x,a,b),loss in old.items():
            n=5*factorial(5)//prod(factorial(x.count(i)) for i in range(5))
            v=actual[x,a,b]
            changes[int(v<loss)-int(v>loss)]+=n
        assert changes[1]==improved and changes[-1]==worse,changes
        print('PASS improved',changes[1],'worse',changes[-1])
if __name__=='__main__':main()
