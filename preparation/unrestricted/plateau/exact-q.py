"""One exact normalized decoder for each rational B,p,q.
Returns (T with its evaluated response layer, achieved Lp,Lq,L).
No data written. Run the internal checks with python3 -IBS exact-q.py.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,runpy,sys,platform
from itertools import product
from collections import Counter
assert __debug__
source=runpy.run_path(str(Path(__file__).with_name('family.py')))
Y=source['Y']
def hist(j,c):return str(Y.index(''.join(sorted('000'+str(j)+str(c)))))
def point(B,p,q):
    B=Q(B);p,q=tuple(map(Q,p)),tuple(map(Q,q))
    assert B>=Q(3,122) and len(p)==len(q)==4 and min(p+q)>=0 and sum(p)==sum(q)==1
    d=min(Q(69,4),Q(75,2)-Q(3,4)/B)
    table,axes=source['make'](d)
    last=table['layers'][2]
    def increment(l,c,y,amount):
        row=last[l]['skip']if c<0 else last[l]['read'][c]
        z=Q(row.get(y,0))+amount
        assert z>=0
        if z:row[y]=str(z)
        else:row.pop(y,None)
    for code,l,c,y,*x in axes:
        assert code==1
        increment(l,c,str(y),sum(Q(a)*b for a,b in zip(x,p+q,strict=True)))
    if B>Q(1,27):
        h=min(Q(1,100),(B-Q(1,35))*q[0])
        for l,z in [(172,1),(177,-1),(173,Q(-7,12)),(178,Q(7,12))]:
            for c in range(5):
                increment(l,c,hist(1,c),z*h)
                increment(l,c,hist(4,c),-z*h)
    Lp=max(Q(11,6)/(d-4),Q(23,6)/d)
    return table,(Lp,B,max(Lp,B))
def norm_and_extract(table):
    for row in table['layers'][2]:
        skip=sum(map(Q,row['skip'].values()))
        assert all(skip+sum(map(Q,z.values()))==1 for z in row['read'])
    row=table['layers'][2][172]
    val=Counter()
    for r in [row['skip'],row['read'][2]]:
        val.update({y:Q(z)for y,z in r.items()})
    return val
if __name__=='__main__':
    print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    p=(Q(1,8),Q(1,4),Q(1,2),Q(1,8))
    for B in [Q(3,122),Q(9,358),Q(21,682),Q(1,27),Q(1,25),Q(2,9),Q(3,4),Q(11),Q(10**10)]:
        table,constants=point(B,p,(0,0,0,1))
        a=norm_and_extract(table)
        if B>Q(1,27):
            t=min(Q(1,3),Q(1,200)/(B-Q(1,35)))
            b=norm_and_extract(point(B,p,(t,0,0,1-t))[0])
            assert sum((b-a).values())==B*t
            norm_and_extract(point(B,p,(1,0,0,0))[0])
        print('PASS B',B,'Lp Lq L',*constants)
