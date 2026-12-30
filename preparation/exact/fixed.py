"""Verify fixed distributions at length six for the published five-letter
tables, and the obstruction to repairing only the last two decisions."""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
from hashlib import sha256
from fractions import Fraction as Q
import runpy

if not __debug__: raise SystemExit('Assertions required')
here=Path(__file__).resolve().parent
rank=runpy.run_path(str(here/'ranks.py'))
model=runpy.run_path(str(here/'model.py'))
names=['machine179','single181','weighted181','local186','reference281']
assert sha256((here/'data/single181.json').read_bytes()).hexdigest()=='a03fe192ba1ba7ef5681fb9eb3ebdc31b5faf66bff76b97b1095252a39d1cd22'
def lin(a,b,r):
    return tuple(r*v+(1-r)*w for v,w in zip(a,b,strict=True))
def initial(i,j):
    return ''.join(sorted([str(r) for r in range(5) if r!=i]+[str(j)]))
words=[''.join(w) for w in combinations_with_replacement('01234',5)]
q=Q(1,63)
n=5**8
expect={
    'machine179':(Q(54,15625),82200,2400),
    'single181':(Q(12,21875),1500,1500),
    'weighted181':(Q(236,459375),1500,1500),
    'local186':(Q(32,65625),0,0),
    'reference281':(Q(32,65625),0,0)}
def check(name):
    doc=model['load']((here/'data'/(name+'.json')).read_bytes())
    widths,peaks,gaps,tested,counts=model['run'](doc)
    assert peaks[:2]==[0,0] and counts==[5**k for k in (6,7,8)]
    def mu(i,j):
        rec=doc['layers'][0][words.index(initial(i,j))]
        v=tuple(Q(rec['next_skip'].get(str(s),'0'))+Q(rec['next_read'][i].get(str(s),'0'))
          for s in range(widths[1]))
        assert sum(v)==1
        return v
    forced={}
    for j in range(5):
        d=mu(j,j)
        ids=[i for i in range(5) if i!=j]
        if name in ('single181','weighted181'):
            s=(j+1)%5
            w=[mu(i,j) for i in ids if i!=s]
            assert len(set(w))==1 and w[0]!=d
            r=Q(3,7) if name=='weighted181' else Q(1)
            assert mu(s,j)==lin(d,w[0],r)
            forced[initial(s,j)+str(s)+str(j)]=r
        if name=='machine179':
            for i in ids:
                assert (mu(i,j)==d)==(i==0 or j==0)
                if i==0 or j==0:
                    forced[initial(i,j)+str(i)+str(j)]=Q(1)
        if name in ('reference281','local186'):
            assert all(d!=mu(i,j) for i in ids)
    total=0
    above=Counter()
    for w,(loss,multiplicity) in gaps.items():
        h,a,b=w[:5],w[5],w[6]
        oracle_lower=q*(1+(h=='01234'))*(sorted(h+a)==sorted('01234'+b))
        lower=oracle_lower+q*forced.get(w,0)
        assert lower<=loss
        if name!='machine179': assert lower==loss,(name,w,lower,loss)
        if loss>oracle_lower: above[loss-oracle_lower]+=multiplicity
        total+=loss*multiplicity
    if name=='single181':assert above=={q:1500}
    if name=='weighted181':assert above=={Q(1,147):1500}
    mu0,exceptional,compulsory=expect[name]
    assert mu0==total/n and above.total()==exceptional
    assert sum(gaps[w][1] for w in forced)==compulsory
    fee=Q(32,65625)+sum((gaps[w][1]*q*t for w,t in forced.items()),Q(0))/n
    assert isinstance(fee,Q) and fee<=mu0 and (fee==mu0)==(name!='machine179')
    print('PASS',name,'exceptional',exceptional,'fixed law forces at least',compulsory,'mean lower',fee,'actual',mu0,'tight',fee==mu0)
    return gaps
if __name__=='__main__':
    tables={name:check(name) for name in names}
    assert tables['reference281']==tables['local186']
    for w,(a,m) in tables['reference281'].items():
        b=tables['single181'][w][0]
        c=tables['weighted181'][w][0]
        assert c==lin([b],[a],Q(3,7))[0]
    assert rank['audit']('single181')==((126,131,136,5),(126,127,128,1))
    print('PASS fixed middle distributions, 3/7 mixture law on all inputs and exact rank')
