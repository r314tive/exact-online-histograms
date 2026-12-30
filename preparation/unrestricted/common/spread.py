"""Sharp one-good-index threshold. Exact rational examples and box check."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from itertools import product, permutations, combinations
from hashlib import sha256
import json,sys,runpy,platform
if not __debug__: raise RuntimeError("Enable assertions")
U=Path(__file__).resolve().parents[1]
env=runpy.run_path(str(U/"variation"/"envelope.py"))
for key in ["E","I","e","rest","bar","unit"]:globals()[key]=env[key]
def summax(points):
    return sum(1-max(p[i] for p in points)for i in range(4))
def closed(i,a,p):
    # Fixed lower bounds on arcs out of i. The last three edge
    # entries are obtained by complementary-pair subtraction.
    assert sum(a.values())==Q(1,4) and min(a.values())>=0
    assert sum(p)==1 and min(p)>=0 and p[i-1]<=Q(3,4)
    J=rest(i)
    b={j:2*p[j-1]-a[j]for j in J}
    assert min(b.values())>=0
    B=sum(b.values())
    assert B==Q(7,4)-2*p[i-1] and Q(1,4)<=B<=Q(7,4)
    target=B-Q(1,4)
    bins={j:(max(Q(),B-1-b[j]),min(Q(3,4),B-b[j]))for j in J}
    assert all(l<=h for l,h in bins.values())
    assert sum(l for l,h in bins.values())<=target<=sum(h for l,h in bins.values())
    amounts=env['within'](bins,target)
    x={}
    for j in J:
        x[e(i,j)]=Q(3,4)+a[j]-amounts[j]
        x[rest(i,j)]=x[e(i,j)]+1-2*(p[i-1]+p[j-1])
    z={(r,c,s):4*a[s] if r==i and c!=r else Q()for r in I for c in I for s in rest(r)}
    both={key:4*v for key,v in x.items()}
    edge,y=env["orient"](p,both,both,z)
    assert edge==x
    env["check_orientation"](p,x,y)
    assert all(y[i,c,j]>=a[j]for j in J for c in J)
    return x,y
def example(a):
    assert set(a)==set(rest(1)) and sum(a.values())==Q(1,4)
    # First point is a peak at 1. At j=2,3,4 the lower bounds
    # at both other small coordinates are attained.
    s=[(Q(3,4),*(a[j]/2+Q(1,24)for j in rest(1)))]
    for j in rest(1):
        p=[Q()]+[a[k]/2 for k in rest(1)]
        p[j-1]+=1-sum(p)
        s.append(tuple(p))
    return s
def check(P,first,qvar=False,decode=False):
    points=[(p,unit(j)if qvar else bar)for j,p in enumerate(P,1)]
    cert=env["certificate"](points)
    val,laws=env["check"](points,cert)
    assert val==first+8*qvar,(P,first,val)
    print("theta",summax(P),"constant q" if not qvar else "moving q",
          "price",val,"group",cert["p"]["group"],"excluded",len(cert["p"]["excluded"]))
    if decode:
        uniform=runpy.run_path(str(U/"search186"/"uniform.py"))
        samples,ratio=uniform["audit"](points,cert,range(len(points)))
        print("PASS exact machine digest",sha256(b"".join(samples[j]for j in range(len(P)))).hexdigest())
    return cert
def runs(full):
    print(platform.platform(),sys.version)
    a={j:Q(1,12) for j in rest(1)}
    P=example(a)
    assert summax(P)==Q(1,2)
    laws=[closed(1,a,p) for p in P]
    assert env['check_family'](P,laws)==(set(I),{1})
    for j,(p,(x,y))in enumerate(zip(P,laws),1):
        for e0,v in x.items():
            expect=(Q(5,6) if 1 in e0 else Q(1,6))if j==1 else (
                Q(5,6)if e0==(1,j)else Q(1,12)if 1 in e0 else Q(j in e0))
            assert v==expect
    print("PASS four profiles, six edges and all rooted flows, sole good index 1")
    alt=[tuple(Q(7,8)if i==j else Q(1,24)for j in I)for i in I]
    assert summax(alt)==Q(1,2)
    delta=Q(1,10**18)
    inner=[tuple((1-delta)*p[k]+delta*(j==k)for k in range(4))for j,p in enumerate(P)]
    assert summax(inner)==(1-delta)/2
    for other,m in [(P,11),(inner,12),(alt,12)]:
        for var in (False,True):check(other,m,var,full)
    triples=[{2:Q(i,16),3:Q(j,16),4:Q(4-i-j,16)}
        for i in range(5)for j in range(5-i)]
    n=0
    for bounds in triples:
        points=example(bounds)
        assert summax(points)==Q(1,2)
        assert env["check_family"](points,[closed(1,bounds,p) for p in points])==(set(I),{1})
        if full:check(points,11,False)
        for ii in I:
            maps=dict(zip(rest(1),rest(ii)))
            fixed={maps[j]:v for j,v in bounds.items()}
            for s in range(7):
                for t in range(8-s):
                    for u in range(8-s-t):
                        p=[Q()]*4
                        p[ii-1]=Q(s,8)
                        for j,h in zip(rest(ii),[t,u,7-s-t-u]):p[j-1]=Q(h,8)+fixed[j]/2
                        closed(ii,fixed,tuple(p));n+=1
    print("PASS",len(triples),"boundary shapes,",n,"rational box selections")
if __name__=="__main__":runs("--full"in sys.argv)
