"""Verify a candidate from another discovery run. No optimizer needed."""
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import sys,runpy
here=Path(__file__).resolve().parent
exact=here.parent/'exact'
base=runpy.run_path(str(exact/'all_profiles.py'))
integer=runpy.run_path(str(exact/'integer.py'))
def check(path):
    raw=Path(path).read_bytes()
    print('checking',Path(path).name,sha256(raw).hexdigest())
    fwd=base['fwd']; rev=base['rev']
    doc=fwd['decode'](raw.decode())
    print('forward',fwd['validate'](doc))
    data=rev['verify'](doc)
    print('backward',data['reached'],data['worst_sum'],data['stops'],data['deficit_histograms'][-1])
    widths,peaks,gaps,tested,counts=base['law']['run'](doc)
    assert list(widths)==data['reached'] and data['worst_sum']==str(max(peaks)) and peaks[:2]==[0,0]
    assert data['stops']==19530 and counts==[5**k for k in (6,7,8)]
    tab=integer['table'](doc)
    for (w,a,b),loss in tab.items():
        key=''.join(map(str,(*w,a,b)))
        assert gaps[key][0]==loss
    ref=(exact/'data/machine179.json').read_bytes()
    assert sha256(ref).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    old=base['law']['load'](ref)
    oldtab=integer['table'](old)
    print('unchanged first',old['layers'][0]==doc['layers'][0],'unchanged last',old['layers'][2]==doc['layers'][2],
          'unchanged middle stopping',all((a['read'],a['skip'])==(b['read'],b['skip']) for a,b in zip(doc['layers'][1],old['layers'][1],strict=True)))
    outcomes=Counter();change=Counter()
    for (w,a,b),loss in tab.items():
        key=''.join(map(str,(*w,a,b)))
        n=gaps[key][1]
        oldloss=oldtab[w,a,b]
        low=Q(1+(len(set(w))==5),63) if sorted((*w,a))==sorted((*range(5),b)) else Q(0)
        assert low<=loss
        outcomes[str(loss)]+=n
        change[oldloss,loss]+=n
    print('distribution',outcomes)
    print('old mean',sum(x*n for (x,y),n in change.items())/5**8,'new mean',sum(y*n for (x,y),n in change.items())/5**8)
    print('improved',sum(n for (x,y),n in change.items() if y<x),'worsened',sum(n for (x,y),n in change.items() if x<y))
    for (x,y),n in sorted(change.items()):
        if x!=y:print(x,'to',y,n)
    print('PASS',Path(path).name)
if __name__=='__main__':
    for name in sys.argv[1:]:check(here/(name+'.json'))
