"""Examples rejecting two stronger but unnecessary interpretations."""
from fractions import Fraction as Q
from pathlib import Path
import runpy
import sys
if not __debug__:
    raise RuntimeError("Run without -O")

audit = runpy.run_path(str(Path(__file__).with_name('check.py')))
ds = audit['tables'](Path(sys.argv[1]) if len(sys.argv)>1 else audit['SOURCE'])
F,T,U = audit['cycle_values'](ds)
for start,w in (('AA','ABAAABB'),('AB','AAAAABB')):
    x = sum(ds[start][w[:j]] for j in range(8))
    print(start,w,'cycle savings',x,float(x))
    assert x < 0
    if start=="AA":assert x==Q(-89050477,3949418088)

raw = (audit['shifts'](F)[0]+audit['shifts'](T)[0]/10+
       Q(7,4)*max(map(abs,T.values()))+Q(15,8)*max(map(abs,U.values())))
print('Raw maxima under X',raw,float(raw))
assert raw > audit['H']/2
print('PASS')
