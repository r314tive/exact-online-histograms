"""Sharp linear segment through a root of 59401*d^2+103706*d-7884675. Uses raw JSON only.
Run with no argument to certify or pass a rational parameter d to emit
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
lo,hi=Q(2355,232),Q(34425,3217)
s0=lo
N=3
nodes=[lo+(hi-lo)*i/N for i in range(N+1)]
nodes[-1]=Q(32,3)
zero=arc['zero']
def d(s):return s
def D(s):return (191*s+2025)/404
def qD(s):return (135+s-4*D(s))/6
def cutoff(s):return 59401*s*s+103706*s-7884675
assert cutoff(nodes[-1])<0<cutoff(hi)
def Z(s):return D(s)
def mass(i,s):
    if i==170:return (4*D(s)-s)/3
    if i in (175,180,185):return s
    if i in (167,172,177,182):return Q(75,2)-s
    if i==168:return 45-qD(s)
    if i>=186:return qD(s)
    return Q(1)
def expense(i,s):return D(s)*mass(i,s)
assert D(lo)==Q(9105,928) and D(hi)==Q(32400,3217)
assert all(45-qD(s)>=Q(75,2)-s>0 for s in (lo,hi))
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
        path=wd/('d34425_3217-'+str(i)+'.json.gz')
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
            if (i,key)==(186,(45,-1)):
                expected=co(-cutoff(s)*qD(s)/(404**2*24*69) for s in nodes)
                assert T[key]==expected
                print('PASS exceptional transition sign exactly opposite to cutoff(d)')
            else:
                assert min(restricted(T[key]))>=0,(i,key)
        assert all(sum(restricted(row)[k]for key,row in T.items() if (i,key)!=(186,(45,-1)))>0 for k in (0,N))
        transitions.append(T)
        if i<166:
            assert all(x==xx[0]for x in xx)
            laws.append(None)
            continue
        X={};Y={}
        for key in set.union(*(set(x)for x in xx)):
            vals=[x.get(key,zero)for x in xx]
            poly=[co(expense(i,s)*v[j]for s,v in zip(nodes,vals))for j in range(9)]
            if i>=186:assert all(degree(a,2)for a in poly)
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
            return 3*D(s)/4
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
    print('PASS 188 positive columns, nonnegative controls through [s0,hi] except explicit cubic, mass ratios, pair degrees, minima and all TV bounds')
    return data,transitions,laws
def build(s,cert):
    data,transitions,laws=cert
    assert s0<=s<=hi and cutoff(s)<=0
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
        tests=[Q(sys.argv[1])] if emit else sorted(set(nodes)|{Q(41,4),Q(52,5)})
        if not emit:assert len(tests)==6
        for s in tests:
            print('BEGIN s',s,'d',d(s),'D',D(s),'Lp',2/D(s),'Lq',3/(150-4*d(s)),flush=True)
            doc,axes=build(s,cert)
            verify(doc,axes,2/D(s),3/(150-4*d(s)))
        print('PASS exact tests',len(tests),flush=True)
    if emit:print(json.dumps([doc,axes],sort_keys=True,separators=(',',':')))
