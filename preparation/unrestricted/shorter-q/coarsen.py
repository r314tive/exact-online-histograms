"""Allocate edits in two groups of rows relative to static187.

A row is the vector of joint continuation masses for a state and the
seventh branch. A label used at just one such row may absorb its
partners there. Only its last-layer answers and this row change.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse,runpy,sys
from itertools import combinations, product
from contextlib import redirect_stdout
from copy import deepcopy
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
ctx=runpy.run_path(str(Path(__file__).with_name('inspect_tables.py')))
ins=ctx['ins']
sec=ctx['sec']
original=ins['read']('static187')[0]['layers'][1]
special={44:167,33:172,26:177,20:182}
choices=[('fixed19',()),('one18',(33,)),('three16',(33,20)),
         ('five15',(33,20,44)),('seven14',(33,20,44,26))]
def limit(s,b):
    if min(s,b)<0:raise ValueError('negative budget')
    return max(14,18-min(s,4)+(b==0),17-b+(b==0))
def select(s,b):
    answer=limit(s,b)
    return next((base,keep) for base,keep in candidates(min(s,4),min(b,3))
                if before(base)+len(dict(choices)[base])-len(keep)==answer)
def before(base):
    return {'fixed19':19,'one18':18,'three16':16,'five15':15,'seven14':14}[base]
def candidates(s,b):
    for base,locations in choices:
        if max(0,len(locations)-1)>b:continue
        for n in range(min(s,len(locations))+1):
            yield base,locations[:n]
def weight(row,b):
    return row['next_skip'] if b==-1 else row['next_read'][b]
def changes(rows):
    return {(i,b)for i,(x,y)in enumerate(zip(original,rows,strict=True))
            for b in range(-1,5) if weight(x,b)!=weight(y,b)}
def field(row,c):
    return row['skip'] if c==-1 else row['read'][c]
def users(mid,i):
    return [(s,b) for s,row in enumerate(mid)for b in range(-1,5)
            if Q(weight(row,b).get(str(i),0))]
def weighted(laws,row,c):
    out=Counter()
    for i,m in row.items():
        for h,a in field(laws[int(i)],c).items():out[h]+=Q(m)*Q(a)
    return +out
def collapse(doc,k):
    _,mid,laws=doc['layers']
    target=special[k]
    present=weight(mid[k],0)
    restore=weight(original[k],0)
    assert users(mid,target)==[(k,0)]
    assert restore=={str(target):'25/41'} and str(target)in present
    assert sum(map(Q,present.values()))==Q(25,41) and len(present)>1
    assert all(len(users(mid,int(i)))>=2 for i in present if int(i)!=target)
    compare=[weighted(laws,present,b)for b in range(-1,5)]
    values=[{h:str(Q(41,25)*p)for h,p in m.items()}for m in compare]
    laws[target]={'skip':values[0],'read':values[1:]}
    mid[k]['next_read'][0]=deepcopy(restore)
    assert [weighted(laws,restore,b)for b in range(-1,5)]==compare
def plan(base,keep):
    doc,axes=ins['read'](base)
    rows=changes(doc['layers'][1])
    modified=dict(choices)[base]
    assert set(keep)<=set(modified)
    assert {s for s,b in rows if b==0 and s in special}==set(modified)
    assert len(rows)==len(modified)+max(0,len(modified)-1)
    restore=set(modified)-set(keep)
    def create(p,q):
        d=sec['lift'](doc,axes,p,q)
        for k in sorted(restore):collapse(d,k)
        assert changes(d['layers'][1])==rows-{(k,0)for k in restore}
        return d
    return create
def moving(laws):
    out=[]
    for law in laws:
        signature={}
        for i,row in enumerate(law):
            for b in range(5):
                s=Counter({h:Q(m) for h,m in row['skip'].items()})
                s.update({h:Q(m)for h,m in row['read'][b].items()})
                assert sum(s.values())==1 and min(s.values())>0
                signature[i,b]=s
        out.append(signature)
    return {i for i,b in out[0] if any(out[0][i,b]!=s[i,b]for s in out[1:])}
def check(base,keep,full):
    create=plan(base,keep)
    variants=[create(sec['unit'](i),sec['unit'](j))for i,j in sec['grid']]
    assert all(v['layers'][:2]==variants[0]['layers'][:2]for v in variants)
    rows=changes(variants[0]['layers'][1])
    s=len(keep)
    b=len(rows)-s
    cost=before(base)+len(dict(choices)[base])-s
    assert cost==limit(s,b),(s,b,cost,base,keep)
    p=moving([v['layers'][2]for v,(a,c) in zip(variants,sec['grid'],strict=True)if c==1])
    q=moving([v['layers'][2]for v,(a,c) in zip(variants,sec['grid'],strict=True)if a==1])
    # Each law is affine in the two vectors, with no cross terms.
    assert (len(p),len(q),len(p|q))==(cost,8,21)
    touched={special[k] for k in set(dict(choices)[base])-set(keep)}
    if touched:sec['common'](variants,touched)
    if full:
        for v,(i,j) in zip(variants,sec['grid'],strict=True):
            sec['verify'](sec['normalize'](v),sec['unit'](i),sec['unit'](j),187)
    print('PASS coarsen',base,keep,'edits',s,b,'prices',len(p),len(q),len(p|q))
def verify(full=False):
    for s,b in product(range(5),range(4)):
        base,keep=select(s,b)
        assert len(keep)<=s and max(0,len(dict(choices)[base])-1)<=b
        assert before(base)+len(dict(choices)[base])-len(keep)==limit(s,b)
    for k in range(12):
        value=min(limit(s,k-s)for s in range(k+1))
        assert value==max(14,19-k,(36-k)//2)
    total=0
    for base,locations in choices:
        for size in range(len(locations)+1):
            for keep in combinations(locations,size):
                check(base,keep,full)
                total+=1
    print('PASS capacity pairs 20 coarsenings',total,'decoded',16*total if full else 0)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument('--all',action='store_true')
    args.add_argument('--emit',nargs=4,metavar=('S','B','P','Q'))
    a=parser.parse_args()
    if a.emit:
        s,b,p,q=a.emit
        try:
            base,keep=select(int(s),int(b))
            p,q=map(sec['vector'],(p,q))
        except (ValueError,argparse.ArgumentTypeError)as e:parser.error(str(e))
        with redirect_stdout(sys.stderr):
            doc=plan(base,keep)(p,q)
            raw=sec['normalize'](doc)
            sec['verify'](raw,p,q,187)
        sys.stdout.buffer.write(raw)
    else:verify(a.all)
if __name__=='__main__':main()
