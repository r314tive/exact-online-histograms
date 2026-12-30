"""Choose which of the four distinguished skip rows to hold fixed.

Bits 0..3 refer to states 21,27,34,45. A set bit freezes the skip
transition by introducing a single decoder label with the same law.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from contextlib import redirect_stdout
import argparse,runpy,sys
if not __debug__:raise SystemExit('Use Python with assertions enabled')
base=Path(__file__).resolve().parent
s=runpy.run_path(str(base/'section.py'))
states=(21,27,34,45)
def collapse(weights,last):
    total=sum(map(Q,weights.values()))
    assert total==Q(8,23)
    def joint(c):
        y=Counter()
        for j,r in weights.items():
            row=last[int(j)]
            table=row['skip'] if c==-1 else row['read'][c]
            for k,x in table.items():
                assert Q(r)>0 and Q(x)>0
                y[k]+=Q(r)*Q(x)/total
        return {k:str(x) for k,x in y.items()}
    new=dict(skip=joint(-1),read=[joint(c) for c in range(5)])
    # Verify a zero unprepared component on every new label.
    for v in s['V']:
        masses=[Q(r.get(str(s['Y'].index(tuple(sorted((*v,c))))),0))
                for c,r in enumerate(new['read'])]
        assert len(set(masses))==1
    for r in new['read']:
        assert sum(map(Q,new['skip'].values()))+sum(map(Q,r.values()))==1
    return new,str(total)
def realize(doc,mask,clones):
    first,middle,last=doc['layers']
    mid=middle.copy()
    end=last.copy()
    for b,i in enumerate(states):
        if (mask>>b)&1:
            row,mass=clones[i]
            mid[i]=dict(middle[i],next_skip={str(len(end)):mass})
            end.append(row)
    return dict(doc,layers=[first,mid,end])
def stages(doc):
    a,m,z=doc['layers']
    return {i:collapse(m[i]['next_skip'],z) for i in states}
def emit(doc,axes,mask,p,q):
    d=s['lift'](doc,axes,p,q)
    raw=s['normalize'](realize(d,mask,stages(d)))
    s['verify'](raw,p,q,197+mask.bit_count())
    return raw
def run():
    doc,axes,last=s['load'](197)
    assert {i for t,i,c,j in axes if not t}==set(states)
    assert all(c==-1 and j not in last for t,i,c,j in axes if not t)
    # A branch stays unchanged or uses its complete normalized mixture.
    variants=[s['lift'](doc,axes,s['unit'](i),s['unit'](j)) for i,j in s['grid']]
    for d in variants:
        clones=stages(d)
        middle=d['layers'][1]
        for mask in range(16):
            out=realize(d,mask,clones)
            first,mid,z=out['layers']
            assert first==d['layers'][0] and z[:197]==d['layers'][2]
            assert len(z)==197+mask.bit_count()
            changed={i for i in range(len(mid)) if mid[i]!=middle[i]}
            assert changed=={i for b,i in enumerate(states) if mask>>b&1}
            for i in changed:
                ((j,mass),)=mid[i]['next_skip'].items()
                assert int(j)>=197 and (z[int(j)],mass)==clones[i]
                assert dict(mid[i],next_skip=middle[i]['next_skip'])==middle[i]
            reached={int(k) for row in mid for table in (row['next_skip'],*row['next_read']) for k in table}
            assert reached==set(range(len(z)))
    print('PASS 16 subsets times 16 vertices with equal branch responses and full reach')
    for mask in range(16):
        p=s['vector']('1/2,1/3,1/9,1/18')
        q=s['vector']('1/13,6/13,5/13,1/13')
        emit(doc,axes,mask,p,q)
    print('PASS every subset forward and backward at an interior point')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mask',type=int,choices=range(16))
    parser.add_argument('--emit',nargs=2,type=s['vector'],metavar=('P','Q'))
    a=parser.parse_args()
    if a.emit:
        if a.mask is None:parser.error('expected --mask 0..15')
        with redirect_stdout(sys.stderr):
            d,axes,_=s['load'](197)
            out=emit(d,axes,a.mask,*a.emit)
        sys.stdout.buffer.write(out)
    elif a.mask is not None:parser.error('expected --emit P Q')
    else:run()
