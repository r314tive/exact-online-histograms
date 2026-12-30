"""Reproduce the exact 194-label table. Execute with Python >= 3.10, assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
from hashlib import sha256
import json

if not __debug__:
    raise SystemExit('assertions required')
here = Path(__file__).resolve().parent
src = here.parents[1] / 'constrained'
A = range(5)
I = range(1,5)
Y = list(combinations_with_replacement(A,5))
U = [tuple(j for j in A if j!=i) for i in A]

def response(f):
    r=[]
    for c in A:
        row={str(Y.index(tuple(sorted((*U[j],c))))):str(Q(x)) for j,x in f(c).items() if x}
        assert sum(map(Q,row.values()))==1
        r.append(row)
    return dict(skip={},read=r)

def replacement():
    a=[response(lambda c:{i:1} if c==0 else {0:1} if c==i else {0:Q(1,4),i:Q(3,4)}) for i in I]
    b=[response(lambda c:{j:Q(1,3 if c in (0,i) else 2) for j in I if j!=i and j!=c}) for i in I]
    d=[response(lambda c:{c:1} if c!=i else {j:Q(1,2) if j==0 else Q(1,6) for j in A if j!=i}) for i in I]
    o=[response(lambda c:{0:1} if c else {j:Q(1,4) for j in I})]
    return a+b+d+o

def routes():
    # Units of 1/56 of middle-state mass. Rank indices of each four-tuple by i.
    out={}
    def put(s,b,a=0,z=0,d=0,o=0,edit=None):
        def vec(v):return v if isinstance(v,list) else [v]*4
        weights=[*vec(a),*vec(z),*vec(d),o]
        assert (s,b) not in out
        out[s,b]=({j:Q(x)/56 for j,x in enumerate(weights,161) if x},edit)
    put(75,-1,'12/7','9/7')
    put(75,0,0,'1/2')
    put(175,0,'32/5','24/5')
    for i,k,r,s,j in zip(I,(45,34,27,21),(119,129,132,141),(170,174,176,177),(84,94,97,98),strict=True):
        u=132+2*i
        def at(x,y=0):return [x if t==i else y for t in I]
        put(k-1,i,at('96/41','64/123'),'16/41')
        put(k+1,i,'32/5','24/5')
        put(75,i,at(0,'2/3'))
        put(r,-1,at('8/7','272/189'),at('82/63','6/7'))
        put(r,0,at('8/7','160/189'),at('26/63','6/7'))
        put(r,i,d=at('4/9'))
        put(u-1,0,'8/9',at(0,'5/2'),o='22/9')
        put(u,-1,at(0,'4/27'),at('8/9'))
        put(u,0,at('16/81','4/81'),at(0,'1/18'),o='26/81')
        put(u,i,d=at('8/9'))
        put(s,0,z=at('140/41'))
        lower={1:{2:65,3:62,4:60},2:{1:88,3:71,4:69},
               3:{1:92,2:79,4:73},4:{1:94,2:81,3:76}}
        for b,t in lower[i].items():
            put(r,b,at('8/27'),at(0,'1/3'),o='4/27',edit=(j,'-1/18'))
            put(t,b,'16/7',at('29/21','12/7'),edit=(j,'1/6'))
            put(t+1,b,z=at('56/123'),edit=(j,'-28/123'))
            put(u,b,['52/81' if x==i else '76/81' if x==b else '40/81' for x in I],
                at(0,'8/9'),o='8/81')
    assert len(out)==95
    return out

def make():
    old=(src/'affine197.json').read_bytes()
    assert sha256(old).hexdigest()=='8b7a5f8e7370c7320ee654db909277530c897edaa7d3b2b3c89240ea2584820d'
    doc=json.loads(old)
    _,middle,last=doc['layers']
    assert len(last)==197
    last[161:177]=replacement()
    new=routes()
    for s,record in enumerate(middle):
        for b,r in enumerate([record['next_skip'],*record['next_read']],-1):
            incoming={int(j):Q(x) for j,x in r.items()}
            row={j if j<161 else j-3:x for j,x in incoming.items() if not 161<=j<177}
            assert bool(set(incoming)&set(range(161,177)))==((s,b) in new)
            if (s,b) in new:
                extra,edit=new.pop((s,b))
                assert not row.keys()&extra.keys()
                row.update(extra)
                if edit:
                    j,x=edit
                    row[j]+=Q(x)/56
            assert all(x>0 for x in row.values()) and sum(row.values())==sum(incoming.values()),(s,b)
            r.clear()
            r.update({str(j):str(x) for j,x in row.items()})
    assert not new
    axes=json.loads((src/'affine197-axes.json').read_bytes())
    for rec in axes:
        if rec[0]:
            assert rec[1]>=177
            rec[1]-=3
        else:assert rec[3]<161
    return doc,axes

def encode(doc):
    return (json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n').encode()

if __name__=='__main__':
    for name,obj in zip(('affine194','affine194-axes'),make(),strict=True):
        out=here/(name+'.json')
        raw=encode(obj)
        if out.exists():assert out.read_bytes()==raw
        else:out.write_bytes(raw)
        print(name,len(raw),sha256(raw).hexdigest())
