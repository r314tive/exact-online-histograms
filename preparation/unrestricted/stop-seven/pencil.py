"""Exact line segments for product price 21. Compressed endpoints suffice.

The checked quantities are the incoming masses, the weighted changes
of the answers and a common minimum for each prepared histogram.
"""
from pathlib import Path
from fractions import Fraction as Q
import gzip,json,runpy,os,sys,platform
from functools import lru_cache
from copy import deepcopy
from itertools import permutations
from contextlib import redirect_stdout
from hashlib import sha256
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
env=runpy.run_path(str(U/'stop-seven/six.py'))
ff=env['ff']
field=env['field']
cap=env['cap']
seg={
  'short':('confined188/short-low','confined188/cap',Q(21,2),Q(119,6),lambda d:6*d/17),
  'whole':('confined188/full-low','confined188/cap',Q(17,3),Q(119,6),lambda d:6*d/17),
  'entry':('stop-seven/split-5','stop-seven/split-17-3',Q(5),Q(17,3),lambda d:6*(d-2)/11),
  'away':('bound21/direct-85-11','bound21/direct-25-3',Q(85,11),Q(25,3),lambda d:d-5),
  'central':('bound21/direct-25-3','bound21/d12',Q(25,3),Q(12),lambda d:2*d/5),
}
zero=ff['zero']
@lru_cache(maxsize=5)
def read(stem):
    src=U/(stem+'.json.gz')
    raw=gzip.decompress(src.read_bytes())
    print('input',stem,len(raw),sha256(raw).hexdigest())
    return ff['decode'](*json.loads(raw,object_pairs_hook=field['unique']))
def fixed(doc):
    a,b,_=doc['layers']
    return a,[(r['read'],r['skip'])for r in b]
@lru_cache(maxsize=2)
def line(which):
    a,b,x,y,_=seg[which]
    u,v=read(a),read(b)
    assert fixed(u[0])==fixed(v[0]) and x<y
    assert {k:h for k,h in u[0].items()if k!='layers'}=={k:h for k,h in v[0].items()if k!='layers'}
    r=[]
    for i,(l,k)in enumerate(zip(u[2],v[2],strict=True)):
        if l==k:r.append(Q(1));continue
        L,R=u[1][i],v[1][i]
        assert L.keys()==R.keys(),('nonproportional',i)
        pivot=min(L)
        w=R[pivot]/L[pivot]
        assert w>0 and all(R[h]==L[h]*w for h in L),('ratio',i)
        r.append(w)
    return u,v,tuple(r)
def metric(laws):
    out={}
    for i,law in ff['observe'](laws).items():
        out[i]=tuple(max(sum(max(0,v[s]-v[t])for v in row.values())
                 for row in law for s,t in permutations(range(k,k+4),2)) for k in (1,5))
    return out
def bounds(which):
    _,_,x,y,inv=seg[which]
    left,right,ratios=line(which)
    print('interval',which,x,y)
    ff['minima']([left,right])
    change=[]
    for i,(u,v,r)in enumerate(zip(left[2],right[2],ratios,strict=True)):
        if u!=v:change.append(i)
        for k in u.keys()|v.keys():
            a,b=u.get(k,zero),v.get(k,zero)
            assert all(p==r*q for p,q in zip(a[1:],b[1:],strict=True)),('weights',i,k,r)
    print('PASS proportional',len(change),change)
    LO,HI=map(metric,[left[2],right[2]])
    assert LO.keys()==HI.keys()
    tight=[]
    for d,t in [(x,LO),(y,HI)]:
        P={i for i,(a,b)in t.items()if a}
        R={i for i,(a,b)in t.items()if b}
        assert len(P)==14 and len(R)==8 and len(P|R)==21
        assert max(a for a,b in t.values())==max(a+b for a,b in t.values())==1/inv(d)
        assert max(b for a,b in t.values())==cap(d)
        tight.append(({i for i,(a,b)in t.items()if a==1/inv(d)},
            {i for i,(a,b)in t.items()if b==cap(d)}))
    A,B=[a&b for a,b in zip(*tight)]
    assert A and B
    print('PASS all d',which,'tight p',sorted(A),'q',sorted(B),'overlap',sorted(P&R))
def interpolate(which,d):
    _,_,x,y,_=seg[which]
    assert x<=d<=y
    u,v,ratios=line(which)
    t=(d-x)/(y-x)
    if t==0 or t==1:
        source=seg[which][int(t==1)]
        return json.loads(gzip.decompress((U/(source+'.json.gz')).read_bytes()),object_pairs_hook=field['unique'])
    doc=deepcopy(u[0])
    _,mid,last=doc['layers']
    for row in mid:row.update(next_skip={},next_read=[{}for _ in range(5)])
    axes=[]
    for i,(left,right,r)in enumerate(zip(u[2],v[2],ratios,strict=True)):
        L,R=u[1][i],v[1][i]
        for j,c in sorted(L.keys()|R.keys()):
            p=(1-t)*L.get((j,c),Q())+t*R.get((j,c),Q())
            assert 0<p<=1
            (mid[j]['next_skip']if c<0 else mid[j]['next_read'][c])[str(i)]=str(p)
        row=last[i]={'skip':{},'read':[{}for _ in range(5)]}
        for c,h in sorted(left.keys()|right.keys()):
            a,b=left.get((c,h),zero),right.get((c,h),zero)
            if a==b:p,*w=a
            else:
                p,*w=(((1-t)*z+t*r*y)/(1-t+t*r)for z,y in zip(a,b,strict=True))
            assert p>0 and p+min(w[:4])+min(w[4:])>=0
            (row['skip']if c<0 else row['read'][c])[str(h)]=str(p)
            if any(w):axes.append([1,i,c,h,*map(str,w)])
    return doc,axes
if __name__=='__main__':
    print(platform.platform(),sys.version)
    for k in sys.argv[1:] or seg:bounds(k)
