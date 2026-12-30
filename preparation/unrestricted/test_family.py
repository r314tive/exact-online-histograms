"""Replay a new affine witness with the two published checkers and a third cost computation."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,runpy,sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
routing=runpy.run_path(str(here.parent/'constrained'/'routing.py'))
section=routing['s']
def load(base):
    def read(name):
        p=here/(base+name+'.json')
        raw=p.read_bytes()
        print(p.name,hashlib.sha256(raw).hexdigest())
        return json.loads(raw,object_pairs_hook=section['base']['rev']['unique'])
    doc,table=read(''),read('-axes')
    ref,_,_=section['load'](197)
    assert doc.keys()==ref.keys() and doc['k']==5
    assert doc['layers'][0]==ref['layers'][0]
    assert len(doc['layers'][1])==179
    for new,old in zip(doc['layers'][1],ref['layers'][1],strict=True):
        assert (new['skip'],new['read'])==(old['skip'],old['read'])
    size=len(doc['layers'][2])
    axes={}
    for t,i,c,j,*z in table:
        p=t,i,c,j
        assert p not in axes and all(type(x)==int for x in p)
        assert t in (0,1) and 0<=i<(size if t else 179) and -1<=c<=4 and 0<=j<(126 if t else size)
        a=tuple(map(Q,z))
        assert len(a)==8 and sum(a[:4])==sum(a[4:])==0 and any(a)
        axes[p]=a
    changing={i for t,i,c,j in axes if t}
    assert not changing & {j for t,i,c,j in axes if not t}
    assert {(i,c) for t,i,c,j in axes if not t}=={(i,-1) for i in routing['states']}
    return doc,axes,changing
def run(base):
    doc,axes,last=load(base)
    size=len(doc['layers'][2])
    seen=set()
    variants=[]
    u=section['unit'];b=section['bary']
    for i,j in [(0,0),*section['grid']]:
        p,q=(u(i),u(j)) if i else (b,b)
        d=section['lift'](doc,axes,p,q)
        if not i:assert d==doc
        v=section['normalize'](d)
        seen.add(hashlib.sha256(v).digest())
        section['verify'](v,p,q,size)
        variants.append(d)
        clone=routing['stages'](d)
        for mask in range(16):
            c=routing['realize'](d,mask,clone)
            assert c['layers'][2][:size]==d['layers'][2]
            assert len(c['layers'][2])==size+mask.bit_count()
            for h in routing['states']:
                if (mask>>routing['states'].index(h)) & 1:
                    fresh=c['layers'][1][h]['next_skip']
                    (label,mass),=fresh.items()
                    assert int(label)>=size and (c['layers'][2][int(label)],mass)==clone[h]
                else:assert c['layers'][1][h]==d['layers'][1][h]
            if (i,j)==(0,0) and mask in (5,15):section['verify'](section['normalize'](c),p,q,size+mask.bit_count())
    assert len(seen)==17
    section['common'](variants,last)
    print('PASS all 16 vertices plus center, no products on a path, 272 clone tests',size)
if __name__=='__main__':run(sys.argv[1])
