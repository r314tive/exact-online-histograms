"""Emit or audit separated191 with a single, parameter-independent T."""
from fractions import Fraction as F
from pathlib import Path
from contextlib import redirect_stdout
from itertools import combinations
from hashlib import sha256
import json,sys,runpy,argparse
if not __debug__:raise SystemExit('enable assertions')
U=Path(__file__).resolve().parents[1]
src=U/'static-review'/'first'
s=runpy.run_path(str(U/'test_family.py'))['section']
def read(name):
    raw=(src/('separated191'+name+'.json')).read_bytes()
    print('separated191'+name,sha256(raw).hexdigest())
    return json.loads(raw,object_pairs_hook=s['base']['rev']['unique'])
def load():
    doc=read('')
    ref,_,_=s['load'](197)
    assert doc.keys()==ref.keys() and doc['k']==5
    assert doc['layers'][0]==ref['layers'][0]
    assert list(map(len,doc['layers']))==[126,179,191]
    for x,y in zip(doc['layers'][1],ref['layers'][1],strict=True):
        assert (x['skip'],x['read'])==(y['skip'],y['read'])
    axes={}
    for mode,i,c,j,*z in read('-axes'):
        key=mode,i,c,j
        assert key not in axes and mode==1 and all(type(v)==int for v in key)
        s['where'](doc,key)
        val=tuple(map(F,z))
        assert len(val)==8 and sum(val[:4])==sum(val[4:])==0 and any(val)
        axes[key]=val
    P={i for (_,i,c,j),z in axes.items() if any(z[:4])}
    Q={i for (_,i,c,j),z in axes.items() if any(z[4:])}
    assert len(axes)==290 and len(P)==12 and len(Q)==8
    assert not P&Q and P|Q==set(range(171,191))
    print('separated groups',sorted(P),sorted(Q))
    return doc,axes,P,Q

def check(pairs):
    doc,axes,P,Q=load()
    blobs=[]
    family=[]
    for p,q in pairs:
        d=s['lift'](doc,axes,p,q)
        assert d['layers'][:2]==doc['layers'][:2]
        assert d['layers'][2][:171]==doc['layers'][2][:171]
        v=s['normalize'](d)
        if p==q==s['bary']:assert v==(src/'separated191.json').read_bytes()
        s['verify'](v,p,q,191)
        blobs.append(v)
        family.append(d)
    s['common'](family,P|Q)
    for i,j in combinations(range(len(pairs)),2):
        varying={k for k,(a,b) in enumerate(zip(family[i]['layers'][2],family[j]['layers'][2],strict=True)) if a!=b}
        if pairs[i][0]==pairs[j][0]:assert varying==Q
        if pairs[i][1]==pairs[j][1]:
            assert not varying&Q
            if max(pairs[i][0])==max(pairs[j][0])==1:assert varying==P
        if max(pairs[i][0])==max(pairs[j][0])==1 and pairs[i][0]!=pairs[j][0] and pairs[i][1]!=pairs[j][1]:
            assert varying==P|Q
    return blobs

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',nargs=2,metavar=('P','Q'))
    opt=parser.parse_args()
    if opt.emit:
        with redirect_stdout(sys.stderr):
            point=tuple(s['vector'](x) for x in opt.emit)
            blob,=check([point])
        sys.stdout.buffer.write(blob)
    else:
        u=s['unit'];b=s['bary'];F4=range(1,5)
        points=[(b,b),*((u(i),u(j)) for i in F4 for j in F4),
                *((b,u(j)) for j in F4),*((u(i),b) for i in F4),
                (s['vector']('1/2,1/3,1/9,1/18'),s['vector']('1/22,2/22,8/22,11/22'))]
        files=check(points)
        assert len(set(files))==26
        print('PASS 26 points and 325 pairwise comparisons, disjoint supports, 12 + 8 labels')
