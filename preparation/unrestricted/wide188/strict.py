"""Apply the three-position audit at the open T-budget M_T < 8/7 and M_r <= 1."""
import os,sys,platform
from pathlib import Path
from hashlib import sha256
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
src=(Path(__file__).resolve().parents[1]/'collapse187'/'skeleton.py').read_text()
print('source',sha256(src.encode()).hexdigest())
def update(old,new):
    global src
    assert src.count(old)==1,old
    src=src.replace(old,new)
# All comparisons are cleared with denominator 7. A strict integer comparison adds one.
# 9 sum g >= 9+3n - (M_T+M_r) when n>0. If n=0 weak is empty.
update('target=9+3*n-(2 if n and not two else 0)','target=(9+3*n)*7-(14 if n else 0)')
update('9*len(g-weak.keys())+3*len(g&weak.keys())','63*len(g-weak.keys())+24*len(g&weak.keys())')
update('9*len(g-weak.keys())+3*len({i==r for i in g&weak.keys()})','63*len(g-weak.keys())+3*sum(7 if side else 8 for side in {i==r for i in g&weak.keys()})')
update('if lhs>sum(max([0]+[v for (i,k),v in cost.items()if (i==r)==side]) for side in (True,False)):continue',
'''Tmax,Rmax=(max([0]+[v for (i,k),v in cost.items()if (i==r)==side]) for side in (False,True))
                if 7*lhs+int(Tmax>0)>8*Tmax+7*Rmax:continue''')
# Pick the guaranteed large positive g entries, using the common threshold 8/21.
update('target=9+3*n-(2 if n else 0)','target=(9+3*n)*7-(14 if n else 0)')
update('6*h+3*len(g[j])>=target','39*h+24*len(g[j])>=target')
src=src.split("if __name__==")[0]
env={}
exec(compile(src,'skeleton-strict','exec'),env)
env['run']()
print('PASS M_T < 8/7, M_r <= 1, same three expected shapes and counts')
