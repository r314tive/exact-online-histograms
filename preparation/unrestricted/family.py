"""Emit an exactly checked completion for any rational pair (p,q).

With default options the terminal layer uses 190 labels at a vertex or edge
midpoint of p, 191 elsewhere. --width 191 uses one common affine family.
--mask 0..15 freezes selected skip transitions of that common family.
--static uses a different 191-label family with all transition rows fixed.
--static --width 190 uses one fixed table per exceptional p, for all q.
"""
import json,argparse,runpy,sys
from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
r=runpy.run_path(str(here.parent/'constrained'/'routing.py'))
s=r['s']
sym=runpy.run_path(str(here.parent/'constrained'/'symmetric.py'))
core=runpy.run_path(str(here.parent/'constrained'/'problem.py'))
A=(0,1,2,3,4); I=A[1:]
def short(p):return sorted(p) in ([0,0,0,1],[0,0,Q(1,2),Q(1,2)])
@lru_cache(None)
def family(tag):
    def read(suffix):
        folder='static191' if tag.startswith('static') else ('flex-review' if tag=='affine194' else 'critique30')
        f=here/folder/(tag+suffix+'.json')
        return json.loads(f.read_bytes(),object_pairs_hook=s['base']['rev']['unique'])
    t=read('');size=int(tag[-3:])
    assert set(t)=={'k','layers'} and t['k']==5 and list(map(len,t['layers']))==[126,179,size]
    a,b,_=core['src']['simple']('machine179')['layers']
    assert a==t['layers'][0]
    assert all((x['skip'],x['read'])==(y['skip'],y['read']) for x,y in zip(b,t['layers'][1],strict=True))
    axes={}
    for f,i,c,j,*z in read('-axes'):
        k=f,i,c,j
        s['where'](t,k)
        d=tuple(map(Q,z))
        assert len(d)==8 and sum(d[:4])==sum(d[4:])==0 and any(d) and k not in axes
        if size==190:assert not any(d[:4])
        if tag.startswith('static'):assert f==1
        axes[k]=d
    assert {i for f,i,c,j in axes if f}.isdisjoint({j for f,i,c,j in axes if not f})
    return t,axes
@lru_cache(None)
def action():
    return dict(sym['state_maps'](core['src']['simple']('machine179'),core))
def permute(t,u):
    # Reindex middle transitions and final responses. Keep the first
    # layer and the first two stopping kernels exactly as in the input.
    assert u[0]==0 and sorted(u)==list(A)
    a,b,d=t['layers']
    pi=action()[u]
    new=[dict(row) for row in b]
    for i,z in enumerate(b):
        target=new[pi[i]]
        target['next_skip']=z['next_skip']
        row=[None]*5
        for c in A:row[u[c]]=z['next_read'][c]
        target['next_read']=row
    ind={str(j):str(s['Y'].index(tuple(sorted(u[k] for k in y)))) for j,y in enumerate(s['Y'])}
    def transform(v):return {ind[k]:x for k,x in v.items()}
    last=[]
    for z in d:
        row=[None]*5
        for c in A:row[u[c]]=transform(z['read'][c])
        last.append(dict(skip=transform(z['skip']),read=row))
    return dict(k=5,layers=[a,new,last])
def build(p,q,width=None,mask=0,static=False):
    assert all(len(v)==4 and min(v)>=0 and sum(v)==1 for v in (p,q))
    assert 0<=mask<16 and width in (None,190,191,194)
    if static:
        if width not in (None,190,191) or mask:raise ValueError('--static requires width 190 or 191 and mask 0')
        if width is None:width=191
    if width is None:width=190 if not mask and short(p) else 191
    if width==190:
        if not short(p) or mask:raise ValueError('190 requires a vertex or edge midpoint of p and mask 0')
        at=tuple(i for i in I if p[i-1])
        half=len(at)==2
        u=next(t for t in action() if tuple(t[j] for j in ((1,2) if half else (2,)))==at)
        a,b=[tuple(v[u[j]-1] for j in I) for v in (p,q)]
        tag='path190' if half else 'star190'
        t,z=family('static'+tag.capitalize() if static else tag)
        doc=permute(s['lift'](t,z,a,b),u)
    else:
        t,z=family('static191' if static else 'affine'+str(width))
        doc=s['lift'](t,z,p,q)
        if mask:doc=r['realize'](doc,mask,r['stages'](doc))
    data=s['normalize'](doc)
    s['verify'](data,p,q,width+mask.bit_count())
    return data
def test():
    # The unaudited choice of permutation is irrelevant to the final verifier.
    # Check every exceptional point under the four unit q's and a nonsymmetric test.
    sample=s['vector']('1/2,1/3,1/9,1/18')
    varying=s['vector']('1/22,2/22,8/22,11/22')
    for count in (1,2):
        for at in combinations(I,count):
            p=tuple(Q(int(j in at),count) for j in I)
            for q in (*map(s['unit'],I),varying):build(p,q)
    for mask in range(16):build(sample,varying,mask=mask)
    assert build(s['bary'],s['bary'])==(here/'critique30/affine191.json').read_bytes()
    for width in (191,194):build(s['unit'](3),varying,width,11)
    try:build(sample,varying,190)
    except ValueError:pass
    else:raise AssertionError
    print('PASS 50 exceptional points, 16 masks, center, two explicit widths, negative control')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--static',action='store_true')
    parser.add_argument('--width',type=int,choices=(190,191,194))
    parser.add_argument('--mask',type=int,choices=range(16),default=0)
    parser.add_argument('--emit',nargs=2,type=s['vector'],metavar=('P','Q'))
    opt=parser.parse_args()
    if opt.emit:
        try:
            with redirect_stdout(sys.stderr):data=build(*opt.emit,opt.width,opt.mask,opt.static)
        except ValueError as e:parser.error(str(e))
        sys.stdout.buffer.write(data)
    elif opt.width is not None or opt.mask or opt.static:parser.error('expected --emit P Q')
    else:test()
