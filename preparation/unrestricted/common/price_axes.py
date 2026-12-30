"""Projection of *conditional* output changes on the two simplices."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,runpy,json
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
U=Path(__file__).resolve().parents[1]
pub=runpy.run_path(str(U/'terminal-exact'/'published.py'))
sec=pub['sec']
Y=pub['Y'];codes=pub["A"]
def changed(name,n):
    t=U/name
    def load(suffix):
        f=t.with_name(t.name+suffix+".json")
        print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
        return json.loads(f.read_bytes())
    table,rows=load(""),load("-axes")
    assert len(table['layers'][2])==n and all(r[0]==1 for r in rows)
    # Work directly on skip + compatible read. For each of the 4
    # directions use the actual vertex minus the common centre.
    D={tuple(r[:4]):tuple(map(Q,r[4:]))for r in rows}
    assert len(D)==len(rows)
    def observed(l,j):
        out=Counter()
        for (h,i,c,k),v in D.items():
            if i==l:
                for x in codes if c<0 else (c,):out[x,k]+=v[j]
        return {k:v for k,v in out.items()if v}
    def active(b):
        dims={}
        for i in range(n):
            col=[observed(i,4*b+j)for j in range(4)]
            keys=set().union(*col)
            if not keys:continue
            for k in keys:assert sum(c.get(k,0)for c in col)==0
            dims[i]=pub["rank"]([[c.get(k,0) for c in col]for k in sorted(keys)])
        assert dims==pub["output_axes"](D,b)
        return dims
    P,R=active(0),active(1)
    T=table["layers"][1]
    out={}
    for i in sorted(P.keys()|R.keys()):
        usage=[]
        for s,z in enumerate(T):
            for b,d in enumerate([z['next_skip'],*z['next_read']],-1):
                if str(i)in d:usage.append((s,b,str(Q(d[str(i)])*56)))
        assert usage
        out[i]=(P.get(i,0),R.get(i,0))
        print("label",i,"p,q",out[i],"uses",usage)
    print("CENSUS",name,sorted(Counter(out.values()).items()))
    return out,observed
if __name__=="__main__":
    for prefix,n in [('refute180/step186/static187',187),('search186/separated190',190),('search186/uniform190',190)]:
        data,obs=changed(prefix,n)
        if n==187:
            assert len(data)==21 and sum(bool(p)for p,q in data.values())==21
            assert sum(bool(q)for p,q in data.values())==8
        else:assert Counter(data.values())=={(3,0):12,(0,3):8}
    print('PASS conditional prices on the product and each constant-q four-vertex slice')
