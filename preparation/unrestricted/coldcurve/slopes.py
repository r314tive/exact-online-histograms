"""Attainment checks for the stated selectors, without a universal optimality claim."""
import runpy
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction as Q
import platform,os,sys
if not __debug__:raise RuntimeError('Assertions required')
print(platform.platform(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
with redirect_stdout(StringIO()):
    f=runpy.run_path(str(Path(__file__).with_name('frozen.py')))
def witness(S,output,k,want):
    r,t=range(2)
    a=output[r][k-170]
    b=output[t][k-170]
    d=f['dist'](S[r][0],S[t][0])
    assert f['check_tv'](output,S,want)==want and f['tv'](a,b)==d*want
    for c in f['A']:
        diffs={y:a[j,y]-b[j,y]for j,y in a.keys()|b.keys()if j==c and a[j,y]!=b[j,y]}
        if sum(map(abs,diffs.values()))==2*d*want:
            print('PASS label',k,'input',c,'d',d,'ratio',want,'increments',*[(''.join(map(str,y)),str(diffs[y]))for y in sorted(diffs)])
            break
    else:raise AssertionError
P=[f['point'](1,3,0,0), f['point'](1,0,3,0)]
S=[(p,f['bar'])for p in P]
for J,ratio in [((),Q(3,10)),((1,),Q(1,3))]:
    out,_=f['splitting']([f['official'](*v)for v in S],J)
    witness(S,out,174,ratio)
P=f['cases'][2];S=[(p,f['bar'])for p in P]
h,t,Y=f['fixed'](P)
laws=[f['change'](p,q,y,h)[0]for(p,q),y in zip(S,Y)]
out,_=f['splitting'](laws,(t,))
hits=0
for r,t in f['choose'](range(len(S)),2):
    for k in range(170,191):
        if f['tv'](out[r][k-170],out[t][k-170])==Q(16,27)*f['dist'](P[r],P[t]):
            print('free width 191, h',h,'two p vectors',*(tuple(int(16*x)for x in P[j])for j in (r,t)),'/ 16')
            witness([S[r],S[t]],[out[r],out[t]],k,Q(16,27))
            hits+=1
assert hits==2
