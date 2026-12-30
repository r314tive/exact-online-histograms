"""Exact rank of the augmented branch response for the affine section.

Uses the complete vertex and branch tests of paper-review/section-audit.py.
Reduce the 20 changing rows modulo the first 177. Then find a common left
kernel and four more kernel lines in each simplex at its four endpoints.
Rather than test ranks at sampled interior points, verify a diagonal block
and a weighted unsigned incidence block identically by affinity.
"""
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
import runpy
if not __debug__:raise SystemExit('Assertions required')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parent/'paper-review'/'section-audit.py'))
class Span:
    def __init__(self):self.b={}
    def reduce(self,row):
        r=Counter(row)
        for k,b in self.b.items():
            t=r[k]
            if t:
                for j,y in b.items():r[j]-=y*t
        return {k:x for k,x in r.items() if x}
    def add(self,r):
        row=self.reduce(r)
        if not row:return None
        k=min(row);d=row[k]
        self.b[k]={k:t/d for k,t in row.items()}
        return k
    def fill(self,rows):
        for r in rows:self.add(r)
        return len(self.b)
def combine(r,d,s):
    t=Counter(r)
    for k,x in d.items():t[k]+=s*x
    return {k:y for k,y in t.items() if y}
def matrix():
    tx,z=env['parse'](env['load']("constrained/affine197.json"),197)
    axes=env['read_axes'](197,tx,z)
    a=env['augmented']
    fix=Span()
    assert fix.fill([a(r) for r in z[:177]])==176
    def reduce(h):return [fix.reduce(a(t)) for t in h[177:]]
    center=reduce(z)
    vertices={(i,j):reduce(env['realize'](axes,tx,z,i,j)[1]) for i,j in env['VERTICES']}
    def mat(p,q):
        r=center
        for v in range(3):
            for d,x in [((v+1,4),p[v]),((4,v+1),q[v])]:
                r=[combine(u,combine(a,b,-1),x-Q(1,4)) for u,a,b in zip(r,vertices[d],vertices[4,4])]
        return r
    return mat,center,vertices
rank=lambda rows:Span().fill(rows)
def pack(arrs):
    return [{(k,c):x for k,r in enumerate(arrs) for c,x in r[i].items()} for i in range(len(arrs[0]))]
def diff(a,b):return [combine(x,y,-1) for x,y in zip(a,b)]
def kernel(a):
    rows=Span()
    lifts={}
    for i,r in enumerate(a):
        v=dict(r); c={i:Q(1)}
        for k,b in rows.b.items():
            t=v.get(k,0)
            if t:
                v=combine(v,b,-t)
                c=combine(c,lifts[k],-t)
        if not v:yield c
        else:
            k=min(v);t=v[k]
            rows.b[k]={k:u/t for k,u in v.items()}
            lifts[k]={k:u/t for k,u in c.items()}
def mul(row,a):
    y=Counter()
    for i,t in row.items():y.update({j:t*x for j,x in a[i].items()})
    return {j:x for j,x in y.items() if x}
def main():
    mat,c,v=matrix()
    lab=tuple(range(1,5))
    def unit(i):return tuple(Q(int(i==s)) for s in lab)
    assert all(mat(unit(i),unit(j))==h for (i,j),h in v.items())
    # In the quotient by the first 177 responses the union of the
    # row spaces has dimension 39. The drift space has dimension 32.
    r=pack(list(v.values()))
    ds=sum([diff(h,c) for h in v.values()],[])
    assert rank(ds)==32 and rank(ds+c)==39
    assert rank(sum(v.values(),[]))==39
    print('PASS 176 fixed, quotient spans 39, differences span 32, constant quotient dimension 7')
    common=list(kernel(r))
    s=Span()
    assert rank(r)==15 and len(common)==s.fill(common)==5
    assert all(not mul(w,h) for h in v.values() for w in common)
    x=env['X']
    def col(word):return 5,x.index(tuple(sorted(word)))
    single={i:col((0,0,0,i)) for i in lab}
    edges={e:col((0,0)+e) for e in combinations(lab,2)}
    assert len(set(single.values())|set(edges.values()))==10
    lines=[]
    for m in (0,1):
        for i in lab:
            a=pack([h for k,h in v.items() if k[m]==i])
            f=next(r for r in kernel(a) if s.reduce(r))
            assert s.add(f) is not None
            lines.append(f)
            scale=None
            for (p,q),h in v.items():
                target=({single[i]} if q!=i else set()) if m else {
                         k for e,k in edges.items() if i in e and p not in e}
                image=mul(f,h)
                assert set(image)==target,(m,i,p,q,target,image)
                for t in image.values():
                    if scale is None:scale=t
                    assert t==scale and t
            assert scale is not None
    assert len(s.b)==13
    print('PASS 5 common relations and 8 independent additional rows with the stated coefficients')
    # The images of all 13 rows vanish modulo the drift space.
    assert rank(ds+[mul(f,h) for h in v.values() for f in lines])==32
    # Positive reweighting of a column does not affect its contribution to rank.
    for n in range(1,5):
        for support in combinations(lab,n):
            graph=[{k:Q(1) for e,k in edges.items() if i in e and set(support)-set(e)} for i in lab]
            diag=[({single[i]:Q(1)} if set(support)-{i} else {}) for i in lab]
            assert rank(graph)==rank(diag)==4-(n==1)
    print('PASS all 15 support patterns, separately for both blocks')
    print('PASS augmented branch rank = 191 - [p is a vertex] - [q is a vertex]')
if __name__=='__main__':main()
