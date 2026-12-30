"""Exact worst-case and mean query budgets for b fair bits.

Arguments after --budget are residual dimension m, bits b, and integer
error quotas a (false negatives), k (false positives) out of 2**b.
All costs refer to queries; arithmetic on exact replies is free.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,sys,runpy,argparse
from itertools import combinations as choose, combinations_with_replacement as multisets
from math import comb
if not __debug__:raise SystemExit('use python3 -IBS')
q=runpy.run_path(str(Path(__file__).with_name('queries.py')))
def budget(m,b,a,k):
    if min(m,b,a,k)<0:raise ValueError('negative argument')
    n=2**b
    if max(a,k)>n:raise ValueError('error quota exceeds number of bit strings')
    if m==0 or a+k>=n:return 0,Q(),0
    t=(m+k)//(k+1)
    u=(k+1)*t-m
    assert 0<=u<=k<n-a
    return t,Q(m+(n-a-k-1)*t,n),u
def check_lengths():
    trials=lists=0
    for m in range(1,9):
        for b in range(4):
            n=2**b
            for a in range(n):
                for k in range(n-a):
                    t,mean,u=budget(m,b,a,k)
                    sizes=(t-1,)*u+(t,)*(n-a-u)
                    assert max(sizes)==t and sum(sizes[:k+1])==m
                    assert Q(sum(sizes),n)==mean
                    # For a fixed number of accepts, exhaustive search over
                    # sorted lengths. Longer traces can be truncated at m.
                    best=best_sum=None
                    for lens in multisets(range(m+1),n-a):
                        lists+=1
                        if sum(lens[:k+1])<m:continue
                        if best is None or lens[-1]<best:best=lens[-1]
                        if best_sum is None or sum(lens)<best_sum:best_sum=sum(lens)
                    assert best==t and best_sum==n*mean
                    trials+=1
    assert budget(9,5,3,3)==(3,Q(21,8),3)
    assert budget(9,6,6,6)[0]==2 and budget(9,7,12,12)[0]==1
    assert budget(10,4,9,7)==(0,Q(),0)
    print('PASS coin count optima',trials,'sorted lists',lists)
def rank(rows):
    pivots={}
    for row in rows:q['add'](pivots,row)
    return len(pivots)
def curve(d,j):
    x=Q(1,j+5)
    y=x**(d+1)
    z=y**(d+1)
    return x,y,z,1-x-y-z
def check_nodes():
    # Build rational full spark configurations over a nonempty known set.
    total=0
    for d,known,n in ((1,(),8),(2,(),12),(2,(q['bar'],),11),(1,(q['bar'],q['unit'](3)),8)):
        M=comb(d+3,3)
        rows=[q['evaluate'](d,r)for r in known]
        m=M-rank(rows)
        state=[]
        j=0
        while len(state)<n:
            r=q['evaluate'](d,curve(d,j))
            j+=1
            if known and not all(rank([*rows,*selected,r])==len(rows)+len(selected)+1 for selected in
                                 choose(state,min(len(state),m-1))):
                continue
            state.append(r)
        for group in choose(state,m):
            assert rank([*rows,*group])==M
            total+=1
        print('PASS evaluation independence D',d,'m',m,'available nodes',n,'tested',comb(n,m))
    assert total>200
    print('PASS evaluation bases',total)
def check_attacks():
    # Every collection of the k shortest accepting paths can be hidden
    # at or below the rank threshold, but not k+1 for the sharp scheme.
    d=1
    ntested=0
    for known in ((),(q['bar'],)):
        knownrows=[q['evaluate'](d,v)for v in known]
        r=rank(knownrows)
        m=4-r
        for b in (1,2,3):
            n=2**b
            for a in range(n):
                for k in range(n-a):
                    t,mean,u=budget(m,b,a,k)
                    blocks=[]
                    j=0
                    for l in (t-1,)*u+(t,)*(n-a-u):
                        block=[]
                        for _ in range(l):
                            block.append(q['evaluate'](d,curve(d,j)))
                            j+=1
                        blocks.append(block)
                    assert j==n*mean
                    for ix in choose(range(n-a),k+1):
                        assert rank(knownrows+[v for i in ix for v in blocks[i]])==4
                        ntested+=1
                    h=knownrows+[v for block in blocks[:k]for v in block]
                    if not h:h=[q['evaluate'](1,q['unit'](0))]
                    assert rank(h)<4
                    pivots={}
                    for row in h:q['add'](pivots,row)
                    f=next(q['kernel'](1,pivots))
                    assert all(q['dot'](f,row)==0 for row in h)
                    assert any(q['dot'](f,q['evaluate'](1,v))for v in q['verts'])
    print('PASS union checks and annihilators',ntested)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--budget',type=int,nargs=4,metavar=('M_MINUS_R','BITS','FN','FP'))
    args=parser.parse_args()
    if args.budget:
        m,b,a,k=args.budget
        try:t,e,u=budget(m,b,a,k)
        except ValueError as err:parser.error(str(err))
        print('worst',t,'worst expected',e)
        if t:print('reject',a,'short paths',u,'length',t-1,'long paths',2**b-a-u,'length',t)
        return
    check_lengths()
    check_nodes()
    check_attacks()
if __name__=='__main__':main()
