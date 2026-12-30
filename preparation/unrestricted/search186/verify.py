"""Verify 190-label certificate on the whole product via 16 vertices and exact axes."""
from pathlib import Path
import math,sys,runpy,hashlib,platform,os,json
from fractions import Fraction as Q
from itertools import product
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
base=home.parent
sec=runpy.run_path(str(base.parent/'constrained'/'section.py'))
I=(1,2,3,4)
A=(0,*I)
Y=sec['Y']
bary,unit=sec['bary'],sec['unit']
def read(p):
 raw=Path(p).read_bytes()
 print('SHA256',hashlib.sha256(raw).hexdigest(),p.name)
 return json.loads(raw,object_pairs_hook=sec['base']['rev']['unique'])
def law(z):
 result=Counter()
 for c in A:
    for m in (z['skip'],z['read'][c]):
       for x,t in m.items():
          result[c,int(x)]+=Q(t)
 return tuple(sorted(result.items()))
def input_data(name):
 doc=read(home/(name+'.json'))
 axes=read(home/(name+'-axes.json'))
 original=read(base.parent/'exact'/'data'/'machine179.json')
 assert doc['layers'][0]==original['layers'][0]
 print('changed seventh responses',sum((z['skip'],z['read'])!=(b['skip'],b['read'])for z,b in zip(doc['layers'][1],original['layers'][1],strict=True)))
 ax={}
 for t,i,c,j,*z in axes:
    assert t==1
    k=t,i,c,j
    assert k not in ax
    sec['where'](doc,k)
    vals=tuple(map(Q,z))
    assert len(vals)==8 and sum(vals[:4])==sum(vals[4:])==0 and any(vals)
    ax[k]=vals
 return doc,ax
def verify(name='separated190'):
 doc,ax=input_data(name)
 n=int(name[-3:])
 assert list(map(len,doc['layers']))==[126,179,n]
 vary={k[1]for k in ax}
 pvar={k[1]for k,r in ax.items()if any(r[:4])}
 qvar={k[1]for k,r in ax.items()if any(r[4:])}
 assert not pvar&qvar and (len(pvar),len(qvar),len(vary))==(12,8,20)
 assert sec['lift'](doc,ax,bary,bary)==doc
 machines=[]
 for p,q in [*product(map(unit,I),repeat=2),(bary,bary)]:
    w=sec['lift'](doc,ax,p,q)
    assert w['layers'][1]==doc['layers'][1]
    sec['verify'](sec['normalize'](w),p,q,n)
    machines.append(w)
 sec['common'](machines,vary)
 vals=[[law(t) for t in doc['layers'][2]]for doc in machines]
 assert {j for j in range(n)if len({v[j]for v in vals})>1}==vary
 print('PASS 16 corners, center, machine179 first layer, identical transitions, common minima, 20 changing laws, 12 p only and 8 q only')
if __name__=='__main__':
 print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
 verify(*sys.argv[1:])
