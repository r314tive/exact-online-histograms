"""Generate alternate 188 base from a saved solution. Only writes to this directory."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('testfit.py'))).items()if not k.startswith('__')})
from collections import Counter
import itertools
from fractions import Fraction as Q
def save_base(sample):
    mid=(Q(1,4),)*4
    doc=sample(mid,mid)
    def vector(v):
        assert v['layers'][:2]==doc['layers'][:2]
        return Counter({(l,c,int(y)):Q(x)for l,r in enumerate(v['layers'][2])for c,s in enumerate([r['skip'],*r['read']],-1) for y,x in s.items()})
    centre=vector(doc)
    ev=[tuple(Q(i==j) for j in range(4)) for i in range(4)]
    vals={(i,j):vector(sample(ev[i],ev[j]))for i,j in itertools.product(range(4),repeat=2)}
    assert set(centre)==set().union(*(set(row)for row in vals.values()))
    axes=[]
    for l,c,y in sorted(centre):
        k=l,c,y
        p=[sum(vals[i,j][k]for j in range(4))/Q(4)-centre[k] for i in range(4)]
        q=[sum(vals[i,j][k]for i in range(4))/Q(4)-centre[k] for j in range(4)]
        for i,j in vals:assert vals[i,j][k]==centre[k]+p[i]+q[j]
        assert not sum(p) and not sum(q)
        if any(p+q):axes.append([1,l,c,y,*map(str,p+q)])
    save('skewbase',[doc,axes])
if __name__=='__main__':
    checksha()
    t=json.loads(gzip.decompress((d/'skewfit.json.gz').read_bytes()))
    m=runpy.run_path(str(u/'ref-upper188/kpack2.py'))
    configure(m['b'],Q(t['ratio']),list(map(Q,t['theta'])))
    m['sample'].__globals__['fit']=t['weights']
    save_base(m['sample'])
    g=runpy.run_path(str(d/'replay.py'))
    layers=g['affine_document'](d/'skewbase.json.gz')
    g['replay'](layers,mass=324)
    print('PASS skewbase',time.process_time())
