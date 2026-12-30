from pathlib import Path
from itertools import combinations as choose, permutations
from collections import Counter
import runpy
P=runpy.run_path(str(Path(__file__).with_name('projection.py')))
I=P['I']; E=P['E']; D=tuple((i,)for i in I)+tuple(P['other'](i)for i in I)+E
def data(g):
    groups=tuple(choose(I,g))
    rr=P['rows'](g)
    def sub(i,s):return tuple(sorted(s[j-1] for j in i))
    def perm(r,s):
        u={sub(d,s):a for d,a in zip(D,r[1:],strict=True)}
        return (r[0],*(u[d]for d in D))
    cover={}
    for i,G in enumerate(groups):
        for r in rr:
            t=perm(r,G+P['other'](*G))
            cover[t]=cover.get(t,0)|(1<<i)
    mask={r:sum(1<<j for j,t in enumerate(r[1:]) if t) for r in cover}
    seen=set()
    sym=[]
    for s in permutations(I):
        table={r:perm(r,s) for r in cover}
        assert all(t in cover for t in table.values())
        assert all(cover[table[r]]==sum(1<<groups.index(sub(G,s)) for i,G in enumerate(groups) if cover[r]&(1<<i))for r in cover)
        sym.append(table)
    return groups,cover,mask,sym
def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x-=y
def small():
    G,M,S,T=data(1)
    for r,W in M.items():
        u,v=S[r]&15,S[r]>>8
        assert u.bit_count()<=3
        for i in bits(W):
            assert all(i+1 in E[j] for j in bits(v))
        if u and v:
            assert v.bit_count()==1
            a,b=E[next(bits(v))]
            assert W==(1<<(a-1))|(1<<(b-1)) and u==15-W
            assert r[0]==-1 and sum(r[1:])==3
    G,M,S,T=data(4)
    assert max(x.bit_count() for x in S.values())==7
    print('PASS singleton split by u,v and full-group maximum seven')
if __name__=='__main__':
    small()
    for g in (1,2,3):
        groups,cover,mask,sym=data(g)
        print(g,Counter((cover[r].bit_count(),mask[r].bit_count()) for r in cover))
