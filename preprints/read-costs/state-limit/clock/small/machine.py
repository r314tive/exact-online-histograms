"""Bundle terminal prepared reads of support <= k-3 with the skips.

Use as tail.compress(k, joined.kernels(k)) before further reductions.
For k=3 the same dictionary as joined is returned. For finite rows the
checker independently verifies nonnegativity and all common capacities.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce, lru_cache
from operator import and_

def compress(k, kernels):
    import finite as f
    if k==3:return kernels
    assert k in (4,5)
    first,second,final=kernels
    S,P,R,H=f.S,f.P,f.R,f.H
    u=(1,)*k
    def h(i,g):return f.change(f.change(u,i,-1),g)
    @lru_cache(None)
    def packed(y):
        terms=Counter({(S,y):Q(1)})
        for d,n in enumerate(y):
            if n:
                w=f.change(y,d,-1)
                if w.count(0)>=3:terms[P,w]+=Q(n,3)
        return terms
    def last(label,c):
        if label[0]!=S:return final(label,c)
        return f.combine(f.normalize(packed(label[1])),lambda l:final(l,c))
    @lru_cache(None)
    def raw(label,b):
        ans,dst=second(label,b)
        joint=f.pieces(dst,S)+f.pieces(dst,R)
        fixed=Counter()
        for (t,y),v in joint.items():
            if t==P and y.count(0)>=3:continue
            fixed[t,y]+=v*packed(y).total() if t==S else v
        return ans,fixed
    def components(label):
        tag=label[0]
        if tag==H:
            _,q,a=label
            if q.count(0)!=1:return []
            i=q.index(0);j=q.index(2)
            assert a is None or a==i
            return [(i,j,Q(1) if a is None else Q(-1,k))]
        if tag=='J':
            q=label[1];return [(q.index(0),q.index(2),Q(-1,2))]
        if tag=='pair':
            _,i,js=label
            return [(i,j,Q(-1,2)) for j in js]
        return []
    @lru_cache(None)
    def center(i,j,b):
        q=h(i,j)
        _,row=raw((H,q,None),b)
        ds=[d for d in range(k) if d not in (i,j,b)]
        return Counter({(P,f.change(q,d,-1)):(1-row.total())/len(ds) for d in ds})
    @lru_cache(None)
    def table(label):
        stops=[];dest=[]
        for b in range(k):
            ans,row=raw(label,b)
            q=row.copy()
            for i,j,c in components(label):
                q.update({t:v*c for t,v in center(i,j,b).items()})
            assert q.total()==1 and min(q.values())>=0,(label,b,q.total(),-q)
            stops.append(ans)
            dest.append(+q)
        cap=reduce(and_,dest)
        s=f.pieces(stops[0],S).total()
        assert cap.total()>=s,(label,cap.total(),s)
        skip=f.mult(cap,s/cap.total()) if s else Counter()
        out=[]
        for stop,q in zip(stops,dest):
            r=Counter({(S,t):v for t,v in skip.items()})
            r.update({(R,t):v for t,v in (q-skip).items()})
            assert r.total()==1 and f.pieces(stop,S).total()==s
            out.append((stop,r))
        return out
    def middle(label,b):return table(label)[b]
    return first,middle,last

if __name__=='__main__':
    import sys,json
    from pathlib import Path
    if not __debug__ or sys.argv[1:] not in (['3'],['4']): raise SystemExit('Use 3 or 4 with assertions enabled')
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    import joined,export
    k=int(sys.argv[1])
    joined.f.kernels=lambda k:compress(k,joined.kernels(k))
    data = json.dumps(export.build(k), sort_keys=True, separators=(',', ':'))
    sys.stdout.buffer.write(data.encode('ascii') + b'\n')
