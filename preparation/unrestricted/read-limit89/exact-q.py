"""Optional exact-q variant on the plateau. Based on plateau/REVIEW.ru.md section 5.
The default check verifies the cancellation on all 630 histories, positivity
and the attaining observed coordinate. No files written.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,runpy,sys,platform
from itertools import combinations_with_replacement
from collections import Counter
assert __debug__
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd/'family.py'))
Y=list(combinations_with_replacement(range(5),5))
def hist(j,c):return Y.index(tuple(sorted((0,0,0,j,c))))
tweak={172:Q(1),177:Q(-1),173:Q(-3,5),178:Q(3,5)}
def point(B,p,q):
    p,q=tuple(map(Q,p)),tuple(map(Q,q))
    B=Q(B)
    assert B>=Q(9,310) and len(p)==len(q)==4 and min(p+q)>=0 and sum(p)==sum(q)==1
    table,axes=env['build'](Q(35,3))
    last=table['layers'][2]
    h=min(Q(1,100),(B-Q(1,36))*q[0])
    for code,l,c,y,*x in axes:
        assert code==1
        row=last[l]['skip']if c<0 else last[l]['read'][c]
        env['add'](row,y,sum(Q(a)*b for a,b in zip(x,p+q,strict=True)))
    for l,z in tweak.items():
        for c,r in enumerate(last[l]['read']):
            env['add'](r,hist(1,c),z*h)
            env['add'](r,hist(4,c),-z*h)
    return table
def observe(table):
    for row in table['layers'][2]:
        skip=sum(map(Q,row['skip'].values()))
        assert all(skip+sum(map(Q,z.values()))==1 for z in row['read'])
    row=table['layers'][2][172]
    val=Counter()
    for r in [row['skip'],row['read'][2]]:
        val.update({y:Q(z)for y,z in r.items()})
    return val
def check():
    table,raw=env['build'](Q(35,3))
    first,mid,last=table['layers']
    norm=env['independent_slopes'](raw)
    axes={(l,c,y):tuple(map(Q,v)) for _,l,c,y,*v in raw}
    zero=(Q(),)*8
    for l in tweak:
        assert norm[l,4]==abs(tweak[l])/36
        assert all(not any(v[:4])for (i,c,y),v in axes.items()if i==l)
        for c,row in enumerate(last[l]['read']):
            for j in (1,4):
                y=hist(j,c)
                assert Q(row[str(y)])+min(axes.get((l,c,y),zero)[4:])>=Q(1,18)
    diff={}
    for y in range(126):
        x=sum(axes.get((172,c,y),zero)[4]-axes.get((172,c,y),zero)[7]for c in (-1,2))
        if x:diff[y]=x
    assert diff=={hist(1,2):Q(1,36),hist(4,2):Q(-1,36)}
    for row in first:
        for x in range(5):
            mu=Counter()
            for rr in (row['next_skip'],row['next_read'][x]):
                mu.update({int(k):Q(v) for k,v in rr.items()})
            for b in range(5):
                assert sum(m*tweak.get(int(l),Q())*Q(w) for s,m in mu.items()
                           for z in (mid[s]['next_skip'],mid[s]['next_read'][b])
                           for l,w in z.items())==0
    print('PASS 3150 prefix coefficients, all shifted masses >=1/18, q slopes, event direction')
    for B in (Q(9,310),Q(1,25),Q(1,7),Q(3,4),Q(11),Q(10**10)):
        p=(Q(1,8),Q(1,4),Q(1,2),Q(1,8))
        t=min(Q(1,3),Q(1,200)/(B-Q(1,36)))
        x=observe(point(B,p,(0,0,0,1)))
        y=observe(point(B,p,(t,0,0,1-t)))
        assert sum((y-x).values())==B*t
        observe(point(B,p,(1,0,0,0)))
        print('PASS exact B',B,'Lp Lq L',Q(1,7),B,max(B,Q(1,7)))
if __name__=='__main__':check()
