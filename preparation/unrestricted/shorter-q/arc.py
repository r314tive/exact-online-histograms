"""An arc of exact machines with fixed width and two sensitivities.

The endpoint test proves proportionality at every moving column except
two. There it tests the contrast after multiplication by each of the
630 prefix rows, for each seventh input. No solver or search required.
"""
from pathlib import Path
import runpy
from fractions import Fraction as Q
import argparse,sys
from itertools import product, permutations
from contextlib import redirect_stdout
from copy import deepcopy
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
ctx=runpy.run_path(str(Path(__file__).with_name('inspect_tables.py')))
ins=ctx['ins']
sec=ins['sec']
ends=[ins['read'](n) for n in ('joint187','edge187')]
lo,hi=Q(5),Q(15,2)
u,v=127,186
def users(mid):
    out=[{}for _ in range(187)]
    for s,r in enumerate(mid):
        for b,row in enumerate([r['next_skip'],*r['next_read']],-1):
            for l,w in row.items():out[int(l)][s,b]=Q(w)
    return out
def terms(z):
    return {(c,int(j)):Q(p) for c,row in enumerate([z['skip'],*z['read']],-1)for j,p in row.items()}
def user_tables():
    (old,A),(new,B)=ends
    assert old['layers'][0]==new['layers'][0]
    assert all((x['skip'],x['read'])==(y['skip'],y['read']) for x,y in
               zip(old['layers'][1],new['layers'][1],strict=True))
    a,b=map(lambda d:users(d['layers'][1]),(old,new))
    ratio={}
    for i,(l,r) in enumerate(zip(old['layers'][2],new['layers'][2],strict=True)):
        assert a[i] and b[i] and min(a[i].values())>0 and min(b[i].values())>0
        ka={k:h for k,h in A.items()if k[1]==i}
        kb={k:h for k,h in B.items()if k[1]==i}
        if i in (u,v):
            assert l==r
            ratio[i]=hi/lo
        elif ka!=kb or l!=r:
            assert a[i].keys()==b[i].keys()
            quotients={b[i][k]/w for k,w in a[i].items()}
            assert len(quotients)==1
            ratio[i]=next(iter(quotients))
        else:continue
        assert ka.keys()==kb.keys()
        for key,z in ka.items():assert all(t==ratio[i]*y for t,y in zip(z,kb[key],strict=True))
    assert A.keys()==B.keys()
    for (t,i,c,j),z in A.items():
        if i not in (u,v):continue
        assert c>=0 and not any(z[4:])
        assert all(w==-y for w,y in zip(z,A[t,v if i==u else u,c,j],strict=True))
    def diff(cols,s,b):
        return sum(cols[u].get((s,y),0)-cols[v].get((s,y),0) for y in (-1,b))
    count=0
    for row in old['layers'][0]:
        for read in row['next_read']:
            mu=Counter()
            for vec in (row['next_skip'],read):
                for s,p in vec.items():mu[int(s)]+=Q(p)
            assert sum(mu.values())==1
            for y in range(5):
                assert sum(p*(hi*diff(a,s,y)-lo*diff(b,s,y))for s,p in mu.items())==0
                count+=1
    assert count==3150
    return ratio
def blend(x,y,t):
    return (1-t)*x+t*y
def combine(a,b,t,scale=Q(1)):
    denom=blend(1,scale,t)
    assert denom>0
    mix={h:blend(Q(a.get(h,0)),scale*Q(b.get(h,0)),t)/denom for h in a.keys()|b.keys()}
    assert all(x>=0 for x in mix.values())
    return {h:str(x)for h,x in mix.items()if x}
def data(d,ratio):
    assert lo<=d<=hi
    t=(d-lo)/(hi-lo)
    (old,A),(new,B)=ends
    doc=deepcopy(old)
    for x,y in zip(doc['layers'][1],new['layers'][1],strict=True):
        x['next_skip']=combine(x['next_skip'],y['next_skip'],t)
        x['next_read']=[combine(i,j,t)for i,j in zip(x['next_read'],y['next_read'],strict=True)]
    for j,c in ratio.items():
        a,b=doc['layers'][2][j],new['layers'][2][j]
        a['skip']=combine(a['skip'],b['skip'],t,c)
        a['read']=[combine(i,k,t,c)for i,k in zip(a['read'],b['read'],strict=True)]
    axes={k:tuple(x/blend(1,ratio.get(k[1],1),t)for x in coeff)for k,coeff in A.items()}
    if not t:assert doc==old and axes==A
    if t==1:assert doc==new and axes==B
    return doc,axes
def norms(axes):
    # Observed output laws, including overlap of read and skip.
    rows={}
    for (t,i,c,j),z in axes.items():
        assert t==1
        for b in (range(5) if c==-1 else (c,)):
            entry=rows.setdefault((i,b),{}).setdefault(j,[Q()]*8)
            for k,y in enumerate(z):entry[k]+=y
    by={}
    for (i,c),f in rows.items():
        assert all(not sum(row[k]for row in f.values())for k in range(8))
        y=by.setdefault(i,[Q(),Q()])
        for l,h in enumerate((0,4)):
            y[l]=max(y[l],max(sum(abs(z[h+a]-z[h+b])for z in f.values())/2
                              for a,b in permutations(range(4),2)))
    return {i:tuple(z) for i,z in by.items()if any(z)}
def slopes(d,a):
    res=norms(a)
    assert len(res)==22 and all(u*v==0 for u,v in res.values())
    assert sum(bool(u)for u,v in res.values())==14
    ap,aq=map(max,zip(*res.values(),strict=True))
    assert ap==4/d and aq==3/(150-4*d),(ap,aq,d)
    assert res[u]==(ap,0) and res[177]==(0,aq)
    return res
def test(full=False):
    ratio=user_tables()
    print('PASS proportionality and 3150 projected contrasts',len(ratio),'rescalings')
    allcorners=[]
    for d in (lo,hi):
        doc,axes=data(d,ratio)
        allcorners.extend(sec['lift'](doc,axes,sec['unit'](i),sec['unit'](j))
                          for i,j in sec['grid'])
    sec['common'](allcorners,range(187))
    print('PASS shared minima at all 32 corners')
    left,right=[slopes(d,a)for d,(_,a)in zip((lo,hi),ends,strict=True)]
    assert set(left)==set(right)
    for i in left:
        assert all(a==ratio.get(i,1)*b for a,b in zip(left[i],right[i],strict=True))
    print('PASS numerator invariant, affine denominator tests on',len(left),'moving columns')
    ds=[Q(11,2),Q(6),Q(13,2),Q(7),Q(96,13)]
    for d in ds:
        doc,axes=data(d,ratio)
        slopes(d,axes)
        if full:
            for i,j in sec['grid']:
                p,q=sec['unit'](i),sec['unit'](j)
                sec['verify'](sec['normalize'](sec['lift'](doc,axes,p,q)),p,q,187)
        print('PASS arc',d,4/d,3/(150-4*d),'verified corners',16 if full else 0)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument('--all',action='store_true')
    args.add_argument('--emit',nargs=3,metavar=('D','P','Q'))
    a=parser.parse_args()
    if a.emit:
        s,p,q=a.emit
        try:d,p,q=Q(s),sec['vector'](p),sec['vector'](q)
        except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
        if not lo<=d<=hi:parser.error('expected 5 <= D <= 15/2')
        with redirect_stdout(sys.stderr):
            doc,axes=data(d,user_tables())
            slopes(d,axes)
            raw=sec['normalize'](sec['lift'](doc,axes,p,q))
            sec['verify'](raw,p,q,187)
        sys.stdout.buffer.write(raw)
    else:test(a.all)
if __name__=='__main__':main()
