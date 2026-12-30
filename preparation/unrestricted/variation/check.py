"""Independent price-certificate verifier. Standard library only, no imports
from the generator. Work in physical units. Check admissibility at the points
themselves, and evaluate each affine separating expression on zero and unit
vectors. This verifier never searches for a feasible point.
"""
from fractions import Fraction as Q
from itertools import combinations as sets
from pathlib import Path
import argparse,json
if not __debug__:raise SystemExit('enable assertions')
I=range(1,5)
edges=list(sets(I,2))
splits=[(e,tuple(i for i in I if i not in e))for e in edges if e[0]==1]

def parse(path):
    def plain(entries):
        d=dict(entries)
        assert len(d)==len(entries),'duplicate key'
        return d
    return json.loads(path.read_bytes(),object_pairs_hook=plain)
def rational(t):
    assert type(t)in(int,str)
    return Q(t)
def indices(s):
    assert type(s)==str and all(c in '1234' for c in s)
    g=tuple(int(c)for c in s)
    assert list(g)==sorted(set(g))
    return g
def point(row):
    assert type(row)==list and len(row)==4
    x=[rational(t)for t in row]
    assert sum(x)==1 and min(x)>=0
    return dict(zip(I,x))
def labels(k):return {''.join(map(str,g)):g for g in sets(I,k)}
def side(g,f,v):
    # The certificate lists two non-root arrows for each pair (i,c).
    assert len(v)==6*len(g)+12
    y={(c,i,j):Q() for i in I for j in I if j!=i for c in I}
    t=iter(v)
    for i in g:
        for c in I:
            if c==i:continue
            u,w=[k for k in I if k!=i and k!=c]
            y[c,i,u]=next(t)/4
            y[c,i,w]=next(t)/4
            y[c,i,c]=(1 if i in f else Q(1,4))-y[c,i,u]-y[c,i,w]
    L={e:next(t)/4 for e in edges}
    H={e:next(t)/4 for e in edges}
    return y,L,H

def check_primal(P,g,f,raw):
    assert type(raw)==list
    v=list(map(rational,raw))
    assert min(v)>=0
    z,L,H=side(g,f,v)
    assert min(z.values())>=0
    for i,j in edges:
        assert L[i,j]+H[i,j]<=1
        assert all(z[c,i,j]+z[c,j,i]<=L[i,j]for c in I)
        for t,u in [(i,j),(j,i)]:
            assert sum(z[u,t,k]for k in I if k not in (i,j))<=H[i,j]
    for p in P:
        for j in I:
            for c in I:
                if c!=j:assert sum(z[c,i,j]for i in I if i not in (j,c))<=2*p[j]
        lower=upper=Q()
        for ef in splits:
            s={e:sum(p[i] for i in e)for e in ef}
            lo=max(L[e]-s[e]for e in ef)
            hi=min(1-H[e]-s[e]for e in ef)
            assert lo<=hi
            lower+=lo
            upper+=hi
        assert lower<=0<=upper

def reject(P,g,weights):
    assert type(weights)==dict and weights
    a={k:rational(v)for k,v in weights.items()}
    assert min(a.values())>0
    low={i:2*min(p[i]for p in P) for i in I}
    high={i:2*(1-max(p[i]for p in P)) for i in I}
    joint={e:2*min(p[i]+p[j]for p in P)for e in edges for i,j in [e]}
    n=6*len(g)+12
    def total(index):
        # All rows are divided by four, including constant terms.
        z,L,H=side(g,(),[Q(k==index)for k in range(n)])
        r={}
        for i,j in edges:
            k,l=[t for t in I if t not in (i,j)]
            r[f'pair.{i}.{j}']=joint[i,j]-L[i,j]-H[k,l]
            r[f'box.{i}.{j}']=1-L[i,j]-H[i,j]
            for c in I:r[f'edge.{i}.{j}.{c}']=L[i,j]-z[c,i,j]-z[c,j,i]
            for x,c in [(i,j),(j,i)]:
                if x in g:r[f'root.{x}.{c}']=z[c,x,c]
                if k in g or l in g:r[f'target.{x}.{c}']=low[x]-z[c,k,x]-z[c,l,x]
                r[f'cap.{x}.{c}']=H[i,j]-z[c,x,k]-z[c,x,l]
        for i in I:
            r[f'star.{i}.lower']=1+low[i]-sum(L[e]for e in edges if i in e)
            r[f'star.{i}.upper']=high[i]-sum(H[e]for e in edges if i in e)
            r[f'triangle.{i}.lower']=high[i]-sum(L[e]for e in edges if i not in e)
            r[f'triangle.{i}.upper']=1+low[i]-sum(H[e]for e in edges if i not in e)
        return sum(mult*r[key] for key,mult in a.items())
    b=total(None)
    assert b<0 and all(total(j)<=b for j in range(n))

def inspect(rows,d):
    assert type(rows)==list and rows
    assert all(type(v)==list and len(v)==2 for v in rows)
    P=[point(v[0]) for v in rows]
    W=[point(v[1]) for v in rows]
    assert type(d)==dict and set(d)=={'p','q'}
    assert type(d['q'])==int and d['q']==8*any(v!=W[0]for v in W)
    p=d['p']
    assert type(p)==dict and set(p)=={'group','fixed','solution','price','excluded'}
    g=indices(p['group'])
    f=indices(p['fixed'])
    assert set(f)<=set(g)
    cost=p['price']
    assert type(cost)==int and cost==sum(0 if i in f else 2 if i in g else 3 for i in I)
    check_primal(P,g,f,p['solution'])
    extrema={i:(min(u[i]for u in P),max(u[i]for u in P))for i in I}
    radius=1-sum(lo for lo,hi in extrema.values())
    if not radius:assert cost==0
    elif radius<=Q(3,4):
        small=all(8*(hi-lo)<=3 for lo,hi in extrema.values())
        fixed=any(lo==hi and lo+2*radius<=1 for lo,hi in extrema.values())
        assert cost==(6 if fixed and small else 8)
    else:assert not f
    tests=labels(len(g)+1)
    assert type(p['excluded'])==dict and tests.keys()==p['excluded'].keys()
    for tag in tests:reject(P,tests[tag],p['excluded'][tag])
    return cost+d['q']

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths',nargs='*',type=Path,help='points.json proof.json, or omit to check the bundled set')
    args=parser.parse_args().paths
    if args:
        if len(args)!=2:parser.error('expected two paths')
        print('PASS price',inspect(*map(parse,args)))
        return
    root=Path(__file__).with_name('certificates')
    n=excluded=0
    for pf in sorted(root.glob('*-proof.json')):
        v=parse(pf)
        data=parse(pf.with_name(pf.name.replace('-proof.json','.json')))
        cost=inspect(data,v)
        print('PASS independent',pf.name,len(data),'price',cost)
        excluded+=len(v['p']['excluded'])
        n+=1
    assert n==27
    print('PASS independent certificates',n,'excluded groups',excluded)
if __name__=='__main__':main()
