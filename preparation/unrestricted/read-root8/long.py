"""Sharp continuation through d=2355/232. Uses raw JSON only.
Run with no argument to certify or pass a rational parameter s to emit
[machine, axes]. Corner coefficients use the established affine format.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from contextlib import redirect_stdout, nullcontext
from copy import deepcopy
from math import comb
import os,runpy,sys,json,gzip
from hashlib import sha256
assert __debug__
wd=Path(__file__).resolve().parent
arc=runpy.run_path(str(wd.parent/'limit188'/'arc.py'))
quad=runpy.run_path(str(wd.parent/'read-wide8'/'quadratic.py'))
K=quad['Q']
s0=K(-71,1)/140
lo,hi=Q(661,500),Q(1856,1365)
N=7
nodes=[lo+(hi-lo)*i/N for i in range(N+1)]
zero=arc['zero']
def g(s):return 214*s-86*s*s
def h(s):return 330*s*s+Q(213,2)*s+540
def d(s):return (426*s+645*s*s-432)/g(s)
def D(s):return h(s)/g(s)
def B(s):return s*g(s)*h(s)
def Z(s):return s*B(s)
def mass(i,s):
    if i==170:return (4*D(s)-d(s))/3
    if i in (175,180,185):return d(s)
    if i in (167,168,172,177,182):return Q(75,2)-d(s)
    if i>=186:return D(s)
    return Q(1)
def expense(i,s):return h(s) if i>=186 else B(s)*mass(i,s)
assert s0<lo and d(s0)==D(s0)==quad['H']
assert d(hi)==Q(2355,232) and D(hi)==Q(9105,928)
def blend(s):
    t=(s-lo)/(hi-lo)
    return tuple(comb(N,i)*t**i*(1-t)**(N-i)for i in range(N+1))
def invert():
    a=[[*blend(s),*[Q(i==j)for j in range(N+1)]]for i,s in enumerate(nodes)]
    for i in range(N+1):
        a[i]=[x/a[i][i]for x in a[i]]
        for j in range(N+1):
            if i!=j:a[j]=[y-a[j][i]*x for x,y in zip(a[i],a[j],strict=True)]
    assert all(v[:N+1]==[Q(i==j)for j in range(N+1)]for i,v in enumerate(a))
    return tuple(tuple(v[N+1:]) for v in a)
inv=invert()
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True))
@cache
def control(vals):return tuple(dot(row,vals)for row in inv)
t0=(s0-lo)/(hi-lo)
shift=tuple(tuple(comb(N-i,j-i)*(1-t0)**(N-j)*t0**(j-i)for j in range(i,N+1))for i in range(N+1))
@cache
def restricted(vals):
    if not any(vals):return (Q(0),)*(N+1)
    return tuple(dot(row,vals[i:]) for i,row in enumerate(shift))
def co(vals):return control(tuple(vals))
def degree(a,n):
    for k in range(n+1):a=tuple(y-x for x,y in zip(a,a[1:]))
    return not any(a)
def certify():
    data=[]
    for i in range(N+1):
        path=wd/('long-'+str(i)+'.json.gz')
        raw=gzip.decompress(path.read_bytes())
        print(sha256(raw).hexdigest(),path.name)
        data.append(arc['decode'](*json.loads(raw)))
    for doc,cols,laws in data:
        assert doc['layers'][0]==data[0][0]['layers'][0]
        assert all((u['read'],u['skip'])==(v['read'],v['skip'])for u,v in zip(doc['layers'][1],data[0][0]['layers'][1],strict=True))
    transitions=[]; laws=[]
    for i in range(188):
        tt=[cols[i]for _,cols,_ in data]
        xx=[rows[i]for _,_,rows in data]
        T={}
        for key in set.union(*(set(t)for t in tt)):
            v=[t.get(key,0)for t in tt]
            if 166<=i<=185:assert len({a/mass(i,s)for a,s in zip(v,nodes)})==1
            T[key]=co(a*Z(s)for a,s in zip(v,nodes))
            assert min(restricted(T[key]))>=0,(i,key)
        assert all(sum(restricted(row)[k]for row in T.values())>0 for k in (0,N))
        transitions.append(T)
        if i<166:
            assert all(x==xx[0]for x in xx)
            laws.append(None)
            continue
        X={};Y={}
        for key in set.union(*(set(x)for x in xx)):
            vals=[x.get(key,zero)for x in xx]
            poly=[co(expense(i,s)*v[j]for s,v in zip(nodes,vals))for j in range(9)]
            if i>=186:assert all(degree(a,3)for a in poly)
            X[key]=tuple(poly)
            Y[key]=tuple(zip(*(restricted(v)for v in poly),strict=True))
            assert all(arc['le'](zero,v)for v in Y[key]),(i,key)
        laws.append(X)
        for v in combinations_with_replacement(range(5),4):
            rows=[Y.get((c,arc['combo'](v,c)),(zero,)*(N+1))for c in range(5)]
            winner=min(rows,key=lambda a:sum(r[0]for r in a))
            assert all(arc['le'](a,b)for row in rows for a,b in zip(winner,row,strict=True)),(i,v)
        qlabel=i in {167,168,172,173,177,178,182,183}
        def bound(s):
            if not qlabel:return expense(i,s)*2/D(s)
            if i in (173,178,183):return expense(i,s)/60
            return expense(i,s)*3/(150-4*d(s))
        allowed=restricted(co(map(bound,nodes)))
        movers=range(5,9) if qlabel else range(1,5)
        for v in Y.values():
            assert all(not any(w[1:5]if qlabel else w[5:])for w in v)
        for c in range(5):
            support={j for b,j in Y if b in (-1,c)}
            for k,ub in enumerate(allowed):
                obs=[arc['plus'](Y.get((-1,j),(zero,)*(N+1))[k],Y.get((c,j),(zero,)*(N+1))[k])for j in support]
                for a,b in combinations(movers,2):
                    tv=sum(abs(v[a]-v[b])for v in obs)/2
                    assert tv<=ub,(i,c,k,a,b,tv,ub)
    print('PASS 188 positive columns, all nonnegative controls on [s0,hi], mass ratios, pair degrees, minima and all TV bounds')
    return data,transitions,laws
def build(s,cert):
    data,transitions,laws=cert
    assert s0<=s<=hi
    b=blend(s)
    doc=deepcopy(data[0][0])
    _,m,L=doc['layers']
    for x in m:
        x['next_skip']={}
        x['next_read']=[{}for _ in range(5)]
    axes=[]
    for i,T in enumerate(transitions):
        for (u,c),v in sorted(T.items()):
            w=dot(b,v)/Z(s)
            if w:(m[u]['next_skip']if c<0 else m[u]['next_read'][c])[str(i)]=str(w)
        if laws[i] is None:continue
        L[i]={'skip':{},'read':[{}for _ in range(5)]}
        for (c,j),v in sorted(laws[i].items()):
            x=tuple(dot(b,w)/expense(i,s)for w in v)
            if x[0]:(L[i]['skip']if c<0 else L[i]['read'][c])[str(j)]=str(x[0])
            if any(x[1:]):axes.append([1,i,c,j,*map(str,x[1:])])
    if s in nodes:assert arc['decode'](doc,axes)==data[nodes.index(s)]
    return doc,axes
if __name__=='__main__':
    emit=len(sys.argv)>1
    with redirect_stdout(sys.stderr)if emit else nullcontext():
        cert=certify()
        verify=runpy.run_path(str(wd.parent/'read-joint89'/'verify.py'))['verify']
        tests=[Q(sys.argv[1])] if emit else sorted(set(nodes)|{Q(4,3),Q(27,20),Q(133,100)})
        if not emit:assert len(tests)==11
        for s in tests:
            print('BEGIN s',s,'d',d(s),'D',D(s),'Lp',2/D(s),'Lq',3/(150-4*d(s)),flush=True)
            doc,axes=build(s,cert)
            verify(doc,axes,2/D(s),3/(150-4*d(s)))
        print('PASS exact tests',len(tests),flush=True)
    if emit:print(json.dumps([doc,axes],sort_keys=True,separators=(',',':')))
