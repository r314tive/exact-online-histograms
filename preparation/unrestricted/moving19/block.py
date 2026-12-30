"""Sharpness of the local three-supplier requirement for a beta improvement.
No search. Compare the old 188 columns and the new normal forms directly."""
from pathlib import Path
from fractions import Fraction as Q
import os,sys,runpy,platform
from itertools import product
if not __debug__:raise SystemExit('use python3 -IBS')
wd=Path(__file__).parent.resolve()
read=runpy.run_path(str(wd/'verify.py'))
load=read['load'];idx=read['idx'];A=read['A'];cv=read['cv']
def word(*v):return tuple(sorted(v))
def old_projection(obj):
    doc,vec=obj
    table=doc['layers'][2]
    am={(l,c,y):tuple(map(Q,a)) for _,l,c,y,*a in vec}
    def delta(s,a):
        values=[]
        support=[(c,cv[a,c])for c in A]
        assert not any((s,c,y)in am for c,y in support)
        P=min(Q(table[s]['read'][c].get(str(y),0))for c,y in support)
        assert not any((s,-1,y)in am for c,y in support)
        return 3*P-sum((1+a.count(c))*Q(table[s]['skip'].get(str(y),0))for c,y in support)
    out={}
    for x in (3,4):
        a=(0,2,2,x);n=(2,2,3,4)
        vals={s:delta(s,a)-delta(s,n)for s in range(len(table))}
        out[x]={s:v for s,v in vals.items()if v}
    print('G',out)
    return out
def local_histories(first):
    for s,k,x in [(4,22,3),(3,28,4)]:
        for v in [word(0,1,1,2,2,x),word(0,1,1,2,x,x)]:
            j=idx[v[:5]]
            t=sum(Q(m.get(str(k),0))for m in [first[j]['next_skip'],first[j]['next_read'][v[5]]])
            assert t*672==40
            print('history',''.join(map(str,v)),'state',k,'weight',t)
def main():
    print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    path=wd.parent/'moving21'
    fixed=[*range(166),187]
    base=None
    for k in ['A-0','A-1','B-0','B-1','C-0','C-1','thirteen']:
        old=load(path/(k+'.json.gz'))
        assert old_projection(old)=={3:{},4:{}}
        if base is None:base=old[0]['layers'][2]
        assert all(base[l]==old[0]['layers'][2][l]for l in fixed)
        assert not {row[1] for row in old[1]}.intersection(fixed)
    baseline=old[0]['layers'][2]
    beta=load(wd.parent/'beta19/end.json.gz')
    two=load(wd/'two.json.gz')
    local_histories(two[0]['layers'][0])
    fixed=[*range(166),187]
    for v,lst in [(beta,[26,46,56,58,150]),(two,[26,46])]:
        vtable=v[0]['layers'][2]
        edits=[i for i in fixed if baseline[i]!=vtable[i]]
        assert edits==lst
        assert {k for k in fixed if k in set(row[1]for row in v[1])}==set()
        print('changed stationary laws',edits)
        val=old_projection(v)
        assert not val[4]and set(val[3])=={*lst,188}
    assert val[3]=={26:Q(-3,2),46:-1,188:3}
    row=two[0]['layers'][1]
    def at(s,lab):return Q(row[s]['next_read'][2].get(str(lab),0))
    assert Q(123,2)*at(20,26)==12
    assert Q(45,2)*at(22,46)==9
    assert Q(45,2)*at(22,188)==Q(9,2)
    assert Q(45,2)*at(46,188)==Q(0)
    # The single new preparation is ready at an external block. The two
    # compensating skips have different carriers and distinct history supports.
    assert two[0]['layers'][2][26]['skip']=={str(idx[(0,0,2,2,3)]):'3/4'}
    assert two[0]['layers'][2][46]['skip']=={str(idx[(0,1,2,2,3)]):'1'}
    assert all(r=={str(cv[(0,2,2,3),c]):'1'}for c,r in enumerate(two[0]['layers'][2][188]['read']))
    print('PASS two stationary edits attain the three-supplier lower bound at fixed root 2 and centre 1')
if __name__=='__main__':main()
