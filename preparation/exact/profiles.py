"""Audit of the pointwise envelope using eight rational transition tables."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb, factorial
from collections import Counter
import runpy, hashlib, platform
if not __debug__: raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
for row in (here/'SOURCES.sha256').read_text().splitlines():
    digest,item=row.split('  ')
    assert hashlib.sha256((here/item).read_bytes()).hexdigest()==digest,item
model=runpy.run_path(str(here/'model.py'))
def q(k):return Q((k-1)**2 * max(0,6-k), 6*(k-2)*comb(k+3,3))
def optimum_mean(k):
    return q(k)*(k+3)*factorial(k)/(2*k**(k+1))+(Q(1,270) if k==3 else 0)
def target(k,w):
    h,a,b=w[:-2],w[-2],w[-1]
    full=len(set(h))==k
    special=sorted(h+a)==sorted(''.join(map(str,range(k)))+b)
    base=q(k)*(1+full)*special
    return base, bool(k==3 and full and a!=b)
expected={'reference3':(10,37,28),'reference4':(35,111,67),'reference281':(126,281,206),
          'small3':(10,28,28),'small4':(35,75,63),'local186':(126,186,171),
          'machine179':(126,179,176),'weighted181':(126,181,171)}
print(platform.system(),platform.machine(),platform.python_version())
for name,widths in expected.items():
    doc=model['load']((here/'data'/(name+'.json')).read_bytes())
    k=doc['k']
    sizes,peaks,gaps,tested,counts=model['run'](doc)
    assert widths==sizes and peaks[:2]==[0,0]
    assert len(gaps)==comb(2*k-1,k)*k*k
    hist=Counter()
    loss=0
    above=0
    for w,(d,n) in gaps.items():
        low,cycle=target(k,w)
        assert d>=low
        if cycle: assert d==Q(1,40)
        elif d>low:above+=n
        hist[str(d)]+=n
        loss+=d*n
    assert above=={'machine179':82200,'weighted181':1500}.get(name,0)
    mean=loss/k**(k+3)
    assert hist.total()==k**(k+3)
    assert (mean==optimum_mean(k))==(above==0)
    assert mean>=optimum_mean(k)
    print('PASS',name,widths,'by deficit',dict(hist),'mean',mean,'diff vs sharp mean',mean-optimum_mean(k))
assert [optimum_mean(k) for k in (3,4,5,6)]==[Q(7,270),Q(9,2560),Q(32,65625),0]
print('PASS 8 machine profiles. The lower bound for arbitrary machines needs the argument in the note.')
