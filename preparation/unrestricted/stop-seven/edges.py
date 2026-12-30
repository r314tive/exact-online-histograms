"""Independent exact-law checks for every endpoint of the five line segments."""
from pathlib import Path
from fractions import Fraction as Q
import runpy,gzip,json,os,sys
from itertools import product
if not __debug__:raise SystemExit('use python3 -IBS')
u=Path(__file__).resolve().parents[1]
c=runpy.run_path(str(Path(__file__).with_name('complete.py')))
pen=c['pen']
sec=c['sec']
rad=c['s']['rad']
ff=c['field']
def main():
    endpoints={}
    for k,item in pen['seg'].items():
        pen['bounds'](k)
        for t in (0,1):
            stem=item[t]
            d=item[t+2]
            expected=item[4](d),c['cap'](d)
            assert endpoints.setdefault(stem,expected)==expected
    assert len(endpoints)==8
    for stem,(inv,B)in endpoints.items():
        doc,axes=json.loads(gzip.decompress((u/(stem+'.json.gz')).read_bytes()),object_pairs_hook=ff['unique'])
        assert c['early'](doc)
        use=ff['apply'](doc,axes,0)
        cases=list(product(c['vertices'],repeat=2))
        cases.extend([(c['quarter'],c['quarter']),
            (tuple(Q(j,11)for j in (0,1,3,7)),tuple(Q(j,7)for j in (1,1,2,3)))])
        for p,q in cases:
            result=use(p,q)
            assert doc['layers'][:2]==result['layers'][:2]
            assert rad['verify'](sec['normalize'](result),p,q,188,0)
        print('PASS endpoints',stem,'Lp Lq L',1/inv,B,1/inv,'cases',len(cases),flush=True)
    print('PASS 8 endpoints 5 segments 144 decodes')
if __name__=='__main__':main()
