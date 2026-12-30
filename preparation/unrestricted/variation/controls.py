"""Corrupt verified examples in memory. Compare two independent checkers."""
from pathlib import Path
from copy import deepcopy
from collections import Counter
import runpy,json
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'envelope.py'))
alt=runpy.run_path(str(here/'check.py'))
def original(rows,d):
    return env['check'](env['profiles'](rows),d)[0]
count=Counter()
def reject(label,a,b):
    for verifier in (original,alt['inspect']):
        try:verifier(a,b)
        except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError,AssertionError):pass
        else:raise AssertionError((label,verifier.__name__))
    count[label]+=1
def main():
    directory=here/'certificates'
    cases=0
    for pf in sorted(directory.glob('*-proof.json')):
        d=alt['parse'](pf)
        rows=alt['parse'](pf.with_name(pf.name.replace('-proof.json','.json')))
        assert original(rows,d)==alt['inspect'](rows,d)
        cases+=1
        for key,z in [('q',8-d['q']),('q',bool(d['q'])),('extra',1)]:
            reject('top '+key,rows,{**d,key:z})
        p=d['p']
        for field,bad in [('group','21'),('group','11'),('fixed','5'),('price',p['price']+1),
                          ('price',float(p['price'])),('solution',p['solution'][:-1]),
                          ('solution',['-1/1000000',*p['solution'][1:]]),
                          ('solution',['1/0',*p['solution'][1:]]),
                          ('solution',['5']*len(p['solution'])),('excluded',[])]:
            reject(field,rows,{'p':{**p,field:bad},'q':d['q']})
        for group,cut in p['excluded'].items():
            v=deepcopy(d)
            del v['p']['excluded'][group]
            reject('omitted dual',rows,v)
            v=deepcopy(d)
            tag=next(iter(cut))
            v['p']['excluded'][group][tag]=0
            reject('zero dual weight',rows,v)
            v=deepcopy(d)
            v['p']['excluded'][group]={'missing.0':1}
            reject('unknown row',rows,v)
        for z in (2,False,-1,'1/0',0.5):
            a=deepcopy(rows)
            a[0][0][0]=z
            reject('parameter',a,d)
        reject('empty',[],d)
    assert cases==27 and count['omitted dual']==79
    for reason,total in sorted(count.items()):print('PASS rejected',reason,total)
    print('PASS two independent verifiers rejected',sum(count.values()),'false cases')
if __name__=='__main__':main()
