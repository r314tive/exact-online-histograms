"""Necessary affine constraints for fixed reached-state laws."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations_with_replacement
from math import comb,prod
import runpy
from collections import Counter
if not __debug__:raise SystemExit('assertions')
here=Path(__file__).resolve().parent
rank=runpy.run_path(str(here/'ranks.py'))['rank']
model=runpy.run_path(str(here/'model.py'))
A=range(5)
rows=list(combinations_with_replacement(A,5))
def simple(tag):
    return model['load']((here/'data'/(tag+'.json')).read_bytes())
def first(doc):
    for w,row in zip(rows,doc['layers'][0],strict=True):
        s={int(i):Q(t) for i,t in row['next_skip'].items()}
        for a,b in enumerate(row['next_read']):
            mu=Counter(s)
            mu.update({int(i):Q(t) for i,t in b.items()})
            assert sum(mu.values())==1
            yield w+(a,),mu
def low(w,b):
    if sorted(w)!=sorted([0,1,2,3,4,b]):return 0
    return 2 if max(w[:5].count(i) for i in A)==1 else 1
def run(tag):
    doc=simple(tag)
    n=len(doc['layers'][1])
    mu=[];target=[];sharp=[];individual=[];unit=[]
    sk=[Q(sum(map(Q,r['skip'].values()))) for r in doc['layers'][1]]
    for w,v in first(doc):
        mu.append(tuple(v[i] for i in range(n)))
        target.append(tuple(low(w,b) for b in A))
        sharp.append(tuple(2 if y==1 and (w[-1]==0 or i==0) else y for i,y in enumerate(target[-1])))
        individual.append(tuple(2 if y else 0 for y in target[-1]))
        unit.append(tuple(int(a in v) for a in range(n)))
    print(tag,n,'rank of law',rank(mu),'distinct',len(set(mu)))
    for test in (target,sharp,individual):
        print('after adding',rank([v+z for v,z in zip(mu,test)]))
    print('skip types',Counter(sk))
    print('constant rank',rank([v+(1,) for v in mu]))
if __name__=='__main__':
    for t in ('machine179','weighted181','single181','local186','reference281'):run(t)
