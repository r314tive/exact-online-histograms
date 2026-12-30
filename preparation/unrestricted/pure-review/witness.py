"""Attainment at 148 pure labels. Exact, no solver. Pass --write once to emit the machine."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
import json,sys,runpy

if not __debug__:raise SystemExit('Enable assertions.')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'verify.py'))
H,A,I,Y,U,V,n,a,d,word,rank=[env[k] for k in ('H','A','I','Y','U','V','n','a','d','word','Echelon')]
X=env['X']
Dfree={(0,0,1,2),(0,0,3,4)}
def unique(pairs):
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)
def labels():
    # Coordinates are (-1,output) for skips and (-2,old part) for prepared reads.
    L={}
    for y in Y:
        if y==A:continue
        row={(-1,y):Q(1)}
        for c in set(y):
            v=list(y);v.remove(c);v=tuple(v)
            if v in U or v in Dfree:continue
            if len(set(y))==4 and y.count(0)<2:
                if 0 in v:row[-2,v]=Q(1,6)
            else:row[-2,v]=Q(y.count(c),3)
        L['S',y]=row
    for v in U+sorted(Dfree):L['P',v]={(-2,v):Q(1)}
    for i in sorted(I):
        J=sorted(I-{i})
        for j in J:
            L[i,j]={(-2,n(i,j)):Q(1),**{(-2,a(i,x)):Q(1,2) for x in J if x!=j}}
        L[i,0]={(-2,n(i,j)):Q(1) for j in J}
    assert len(L)==148 and len(rank(list(L.values())).by)==148
    return L

def factor(L,row):
    q={}
    residual=Counter(row)
    def take(name,coef):
        assert coef>=0,(name,coef)
        if coef:
            q[name]=coef
            for k,x in L[name].items():residual[k]-=coef*x
    for (c,v),x in row.items():
        if c==-1:take(('S',v),x)
    for v in U+sorted(Dfree):take(('P',v),residual[-2,v])
    for i in sorted(I):
        J=sorted(I-{i})
        x,j,k=J
        h0=Q(residual[-2,n(i,j)]+residual[-2,n(i,k)],2)-residual[-2,a(i,x)]
        take((i,0),h0)
        for t in J:take((i,t),residual[-2,n(i,t)])
    assert all(x==0 for x in residual.values())
    return q

def terminal(row):
    # Residual coordinates (c,y) give the final answer y directly.
    skip={}
    read=[Counter() for c in A]
    pre=Q()
    for (c,v),x in row.items():
        assert x>0
        if c==-1:skip[str(Y.index(v))]=x
        elif c==-2:
            pre+=x
            for h in A:read[h][str(Y.index(word(*v,h)))]+=x
        else:
            assert c in v
            read[c][str(Y.index(v))]+=x
    size=sum(skip.values())+sum(read[0].values())
    assert size>0 and all(sum(skip.values())+sum(r.values())==size for r in read)
    # Check that all the claimed preparation, and no more, can be extracted.
    possible=sum(min(read[c][str(Y.index(word(*v,c)))] for c in A) for v in V)
    assert possible==pre
    def norm(r):return {j:str(x/size) for j,x in r.items() if x}
    return {'skip':norm(skip),'read':[norm(r) for r in read]},size

def build():
    bare=runpy.run_path(str(H/'constrained'/'relax_bare.py'))
    doc=bare['env']['src']['simple']('machine179')
    lp,peak,obj,offset,cost=bare['formulate'](doc)
    raw=(here/'pure-factored148.json').read_bytes()
    print('pure-factored148.json',sha256(raw).hexdigest())
    inp=json.loads(raw,object_pairs_hook=unique)
    values={int(k):Q(v) for k,v in inp.items()}
    assert len(values)==len(inp)==9555 and min(values.values())>0
    assert all(0<=k<len(lp.var) for k in values)
    dot=lambda r:sum(x*values.get(k,0) for k,x in r.items())
    assert all(lo<=dot(row)<=hi for row,(lo,hi) in zip(lp.rows,lp.bounds,strict=True))
    assert Q(offset+dot(obj),336*5**7)==Q(48,15625)
    per=defaultdict(dict)
    for k,key in enumerate(lp.var):
        if key[0]=='k':
            b=doc['layers'][1][key[1]]
            assert values.get(k,0)==56*sum(map(Q,b['skip'].values()))
        elif len(key)==4 and k in values:
            s,b,c,v=key
            per[s,b][c,v if c==-2 else Y[v]]=values[k]
    L=labels()
    idx={key:i for i,key in enumerate(L)}
    final=[]
    sizes=[]
    for r in L.values():
        u,v=terminal(r);final.append(u);sizes.append(v)
    pure=[]
    routes={}
    for ab,row in sorted(per.items()):
        if all(c<0 and w!=A for c,w in row):
            q=factor(L,row)
            pure.append(row)
            routes[ab]={str(idx[h]):str(sizes[idx[h]]*x/56) for h,x in q.items()}
        else:
            label,v=terminal(row)
            routes[ab]={str(len(final)):str(v/56)}
            final.append(label)
    assert len(pure)==926 and len(per)==1049 and len(final)==271
    for i,row in enumerate(final):
        s=sum(map(Q,row['skip'].values()))
        p=sum(min(Q(row['read'][c].get(str(Y.index(word(*v,c))),0)) for c in A) for v in V)
        assert (str(Y.index(A)) not in row['skip'] and s+p==1)==(i<148)
    assert len(rank(pure).by)==148
    for i,row in enumerate(doc['layers'][1]):
        row['next_skip']=routes.get((i,-1),{})
        row['next_read']=[routes.get((i,b),{}) for b in A]
    doc['layers'][2]=final
    print('PASS 59,939 LP rows, middle probabilities unchanged, 926 pure branches, rank and pure factor 148')
    return doc

def main():
    doc=build()
    section=runpy.run_path(str(H/'constrained'/'section.py'))
    buf=section['normalize'](doc)
    # The existing forward and reverse checks are independent of LP feasibility.
    section['verify'](buf,section['bary'],section['bary'],271)
    dst=here/'machine-pure148-total271.json'
    if sys.argv[1:]==['--write']:
        with dst.open('xb') as f:f.write(buf)
    else:assert not sys.argv[1:]
    assert dst.read_bytes()==buf
    print('PASS reconstruction from scratch',dst.name,sha256(buf).hexdigest())
if __name__=='__main__':main()
