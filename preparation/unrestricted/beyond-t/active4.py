"""Identify all entries that vanish at the right corner, in the final machine numbering."""
from pathlib import Path
import runpy, os, sys, json, gzip
from fractions import Fraction as Q
assert __debug__
wd=Path(__file__).resolve().parent
ver=runpy.run_path(str(wd/'proof.py'))
d=ver['d'];K=ver['K'];cut=ver['cut'];nodes=ver['nodes']
def slack(z):return Q(279,8)-(4*z+5*d(z))/3
assert all(8*(z-4)*slack(z)==-104*z*z+1175*z-1116 for z in [*nodes,cut])
assert slack(cut)==0 and min(map(slack,nodes))>0
def read(name):return json.loads(gzip.decompress((wd/name).read_bytes()))[0]['layers'][1]
def cols(rows):
    return {(i,c,int(j)):Q(v)for i,row in enumerate(rows)for c,r in enumerate([row['next_skip'],*row['next_read']],-1)for j,v in r.items()}
C=[cols(read('wide-'+str(i)+'.json.gz')) for i in range(9)]
print('Endpoint D',cut,'d',d(cut),'epsilon',2*d(cut)/cut-2,flush=True)
tight={}
for key in sorted(set.union(*(set(c)for c in C))):
    weights={raw.get(key,0)/slack(z)for z,raw in zip(nodes,C,strict=True)}
    if len(weights)==1:
        tight[key]=min(weights)
        print('T',key,'=',tight[key],'* (279/8-(4D+5d)/3)')
print('exactly proportional positive entries',len(tight),flush=True)
assert len(tight)>=1
end=read('wide-endpoint.json.gz')
names={(i,c,int(j))for i,row in enumerate(end)for c,r in enumerate([row['next_skip'],*row['next_read']],-1)for j in r}
gone=set.union(*(set(c)for c in C))-names
print('lost',len(gone),'extra losses',sorted(gone-set(tight)),flush=True)
assert len(tight)==54 and gone-set(tight)=={(141,0,186),(141,0,187)}
for key in sorted(gone-set(tight)):
    weights={raw.get(key,0)/slack(z)/ver["qD"](z)for z,raw in zip(nodes,C,strict=True)}
    assert len(weights)==1 and min(weights)>0
    print("T",key,"=",min(weights),"* M * (279/8-(4D+5d)/3)")
assert all(z*14>d(z)+64 for z in [*nodes,cut])
print("PASS all 56 losses and exact contact")
