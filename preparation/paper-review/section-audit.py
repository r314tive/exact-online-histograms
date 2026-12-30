"""Independent rational audit of affine197 and affine201.

Use nice -n 15 /usr/bin/python3 -IBS paper-review/section-audit.py
Inputs are seven JSON files and our own earlier mix-audit.py. No LP solver.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit("Assertions required")
lib = runpy.run_path(str(Path(__file__).with_name("mix-audit.py")))
A, I, Y, X, EXT = (lib[k] for k in ("A","I","Y","X","EXT"))
load, decode, split, advance, pack = (lib[k] for k in ("load","decode","split","advance","pack"))
verify, target, expected = (lib[k] for k in ("verify_row","target","expected_price"))
VERTICES = tuple(product(I,repeat=2))
D = load("exact/data/machine179.json")
assert D["k"] == 5 and list(map(len,D["layers"])) == [126,179,176]
FIRST, MID, _ = D["layers"]
STOPS = [decode(r) for r in MID]
MULT = Counter(tuple(sorted(w)) for w in product(A,repeat=5))


def prefix():
    stop, trans = zip(*(split(r,179) for r in FIRST))
    c1, c2, pasts = [], [], {}
    for i,h in enumerate(Y):
        start = {i:Q(1)}
        c1.append((h,None,pack(start),MULT[h]))
        for a in A:
            mu = advance(start,trans,a)
            pasts[h+(a,)] = mu
            c2.append((h+(a,),None,pack(mu),MULT[h]))
    lib["check_layer"](stop,c1)
    lib["check_layer"](STOPS,c2)
    assert len(pasts)==630 and sum(n for *_,n in c2)==5**6
    return pasts


PASTS = prefix()


def parse(doc,width):
    first,mid,last = doc["layers"]
    assert doc["k"]==5 and first==FIRST and len(last)==width
    stop, tx = zip(*(split(r,width) for r in mid))
    assert list(stop)==STOPS
    return {(i,b):q for i,r in enumerate(tx) for b,q in r.items()}, [decode(r) for r in last]


def fees(routes, answers, point, match=True):
    # An integer accumulator over the full response, separately for each
    # histogram, sixth letter, seventh letter and each possible eighth letter.
    z = [sum(verify(r).values()) for r in answers]
    scale = lcm(*(m.denominator for r in answers for m in r.values()))
    packed = [[(c*126+t,int(scale*m)) for (c,t),m in r.items()] for r in answers]
    ready = [int(scale*m) for m in z]
    tx = [{b:routes[i,b] for b in (-1,)+A} for i in range(179)]
    out, seen = {}, set()
    for w, mu in PASTS.items():
        for b in A:
            d, dist = pack(advance(mu,tx,b))
            cells, mass = defaultdict(int), 0
            for j,u in dist:
                seen.add(j)
                mass += u*ready[j]
                for k,v in packed[j]:
                    cells[k] += u*v
            de = d*scale
            oracle, best = target(tuple(sorted(w+(b,))))
            assert len(cells)==len(oracle)
            for (c,t),m in oracle.items():
                assert cells[c*126+t]*m.denominator==de*m.numerator, (w,b,c,t)
            val = 336*(best-Q(mass,de))
            assert val>=0
            if match:
                assert val==expected(w,b,point), (point,w,b,val)
            out[w,b]=val
    assert len(out)==3150 and seen==set(range(len(answers)))
    return out


def statistics(vals, baseline):
    weighted, improved, worse = Q(), 0, 0
    for (w,b),v in vals.items():
        n = 5*MULT[w[:5]]
        weighted += n*v
        improved += n*(v<baseline[w,b])
        worse += n*(v>baseline[w,b])
    return max(vals.values())/336, weighted/(336*5**8), improved, worse


def variable(w):
    if len(set(w))==4 and w.count(0)>=2:
        return next(i for i in I if i not in w)
    return 0


def compare():
    orig = fees(*parse(D,176), None, False)
    assert statistics(orig,orig)==(Q(17,252),Q(54,15625),0,0)
    for name,n,mean,words in [("better179",176,Q(358,109375),3600),
                              ("swap179",179,Q(554,171875),5400)]:
        obj = load("constrained/"+name+".json")
        if name=="better179":
            assert obj["layers"][2]==D["layers"][2]
        vals = fees(*parse(obj,n), None, False)
        assert statistics(vals,orig)==(Q(17,252),mean,words,0)
    by, improved = Counter(), Counter()
    for (w,b),old in orig.items():
        n = 5*MULT[w[:5]]
        i = variable(w)
        if i:
            cat = "zero" if b==0 else "missing" if b==i else "other"
            assert old == Q(w.count(0),3)*(10 if b==0 else 5)
            by[i,cat] += n
        else:
            now = expected(w,b,None)
            assert all(expected(w,b,p)==now for p in VERTICES)
            assert old>=now
            if old>now:
                assert len(set(w))==5 and b!=0 and w.count(b)==2
                assert old==Q(40,3)
                improved[old-now] += n
    assert improved=={Q(8,3):3600,Q(8):3600}
    assert by=={(i,k):m for i in I for k,m in (("zero",3300),("missing",3300),("other",9900))}
    print("PASS D, better179 and swap179, class costs and multiplicities",flush=True)
    return orig


def read_axes(n,tx,z):
    book = {}
    for rec in load(f"constrained/affine{n}-axes.json"):
        assert len(rec)==12 and all(type(t) is int for t in rec[:4])
        tag,i,c,t,*a = rec
        assert tag in (0,1) and all(type(m) is str for m in a)
        u,v = tuple(map(Q,a[:4])),tuple(map(Q,a[4:]))
        assert sum(u)==sum(v)==0 and (any(u) or any(v))
        key = tag,i,c,t
        assert key not in book
        if tag==0:
            assert c==-1 and i in (21,27,34,45) and 126<=t<=131 and not any(v)
            init=tx[i,c][t]
        else:
            assert 177<=i<n and c in A and 0<=t<126
            init=z[i][c,t]
        assert 0<=init+min(u)+min(v)<=init+max(u)+max(v)<=1
        book[key]=u,v
    assert len(book)==(396 if n==197 else 444)
    assert {i for tag,i,c,t in book if tag}==set(range(177,n))
    assert {i for tag,i,c,t in book if not tag}==({21,27,34,45} if n==197 else set())
    return book


def realize(axes,tx,z,a,d):
    routes={k:r.copy() for k,r in tx.items()}
    last=[r.copy() for r in z]
    for (tag,i,c,t),(u,v) in axes.items():
        row,key=(last[i],(c,t)) if tag else (routes[i,c],t)
        row[key]+=u[a-1]+v[d-1]
        assert row[key]>=0
        if row[key]==0:
            del row[key]
    for key in tx:
        assert sum(tx[key].values())==sum(routes[key].values())
    return routes,last


def minimizers(rows):
    for cols in EXT.values():
        idx=set(range(5))
        for r in rows:
            vals=[r.get(k,0) for k in cols]
            lo=min(vals)
            idx.intersection_update(k for k in range(5) if vals[k]==lo)
        assert idx


def augmented(r):
    return r | {(5,X.index(v)):x for v,x in lib["prepared"](r).items()}


def branch(mu,z):
    r,actual=Counter(),Counter()
    for j,u in mu.items():
        r.update({k:u*m for k,m in z[j].items()})
        actual.update({v:u*m for v,m in lib["prepared"](z[j]).items()})
    assert dict(actual)==lib["prepared"](r)
    return dict(r)


def rank(rows):
    # Sparse ordinary Gaussian elimination, entirely over Q.
    pivots={}
    for row in rows:
        rem={k:Q(m) for k,m in row.items() if m}
        while rem:
            col=min(rem)
            a=rem[col]
            if col not in pivots:
                pivots[col]={k:x/a for k,x in rem.items()}
                break
            for k,x in pivots[col].items():
                v=rem.get(k,0)-a*x
                if v:
                    rem[k]=v
                else:
                    rem.pop(k,None)
    return len(pivots)


def compression_bound(tx,z,axes,variants):
    # Conditional statement. Any alternative keeping the same final response
    # law on every (middle state, observed branch) and attaining the same mean
    # must preserve the branchwise maximal prep at EACH old histogram.
    n=len(z)
    moving={(i,c) for tag,i,c,t in axes if not tag}
    assert rank([r for key,r in tx.items() if key not in moving])==n
    # The routing matrix has full column rank at every parameter pair.
    # Check branch maximality plus a common minimizing incoming letter.
    for key,mu in tx.items():
        ref=branch(mu,z)
        if key in moving or any(i>=177 for i in mu):
            minimizers([ref]+[branch(a[key],b) for a,b in variants])
    rows=[augmented(r) for r in z]
    assert rank(rows)==191
    assert rank(rows[:177])==176
    var_rows=[[augmented(r) for r in last] for routes,last in variants]
    assert all(rank(rr)==189 for rr in var_rows)

    # A uniform lower bound valid also between vertices. Select twelve
    # variable rows. Modulo the constant rows and all possible drifts of
    # those twelve, the projected rows always have rank nine.
    chosen=([179,180,183,184,187,188,191,192,193,194,195,196] if n==197 else
            [180,181,185,186,190,191,195,196,197,198,199,200])
    space=rows[:177]
    for arr in var_rows:
        for i in chosen:
            d=Counter(arr[i])
            d.subtract(rows[i])
            space.append(d)
    dims=(rank(space),rank(space+[rows[i] for i in chosen]))
    assert dims==(204,213),dims
    print("PASS branch ranks at center 191 and at all vertices 189,",
          "uniform lower bound",176+dims[1]-dims[0],flush=True)


def audit(n,orig):
    tx,z=parse(load(f"constrained/affine{n}.json"),n)
    axes=read_axes(n,tx,z)
    center=fees(tx,z,None)
    assert statistics(center,orig)==(Q(17,252),Q(48,15625),33600,0)
    variants=[]
    for a,d in VERTICES:
        routes,last=realize(axes,tx,z,a,d)
        vals=fees(routes,last,(a,d))
        assert statistics(vals,orig)==(Q(17,252),Q(48,15625),56700,16500)
        assert max(vals[k]-orig[k] for k in vals)==3
        variants.append((routes,last))
    for j in range(177,n):
        minimizers([z[j]]+[last[j] for _,last in variants])
    # No moving transition reaches a moving terminal row. Thus all branch
    # responses are affine. All minima remain linear by the preceding check.
    assert not ({t for tag,i,c,t in axes if not tag} &
                {i for tag,i,c,t in axes if tag})
    print("PASS",n,"center and 16 vertices, all stops and preparation,",
          "improved/worse at center 33600/0 and at vertices 56700/16500",flush=True)
    compression_bound(tx,z,axes,variants)
    return tx,z,variants


def same_laws(s,t):
    # Equality of entire branch laws for both constructions. No matching
    # decoder-label permutation is needed.
    r,z,v=s
    h,y,w=t
    for key in r:
        assert branch(r[key],z)==branch(h[key],y)
        if any(j>=177 for j in r[key]) or any(j>=177 for j in h[key]):
            for (p,a),(q,b) in zip(v,w):
                assert branch(p[key],a)==branch(q[key],b)
    print("PASS identical branch laws for both widths")


if __name__=="__main__":
    original=compare()
    left=audit(197,original)
    right=audit(201,original)
    same_laws(left,right)
    print("All checks passed.")
