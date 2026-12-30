"""Common table on the product, width 188, 9/2 <= d <= 5.
Prove the two arcs by endpoint and polynomial checks. --all also replays
interior tables. --affine D exports [machine,axes]. --emit D P Q exports
one table, with P and Q comma-separated rational simplex vectors.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations, combinations_with_replacement
from contextlib import redirect_stdout, nullcontext
from copy import deepcopy
from hashlib import sha256
import sys, json, os, runpy, argparse
if not __debug__:raise SystemExit('run python3 -IBS arc.py')
here=Path(__file__).resolve().parent
U=here.parent
W=188
alphabet=range(5)
hist=list(combinations_with_replacement(alphabet,5))
index={y:i for i,y in enumerate(hist)}
def combo(v,c):return index[tuple(sorted((*v,c)))]
zero=(Q(),)*9
def value(v,s,t):return v[0]+v[1+s]+v[5+t]
def plus(u,v):return tuple(x+y for x,y in zip(u,v,strict=True))
def le(u,v):
    # Equivalent to u <= v on all 16 corners, hence the whole product.
    g=[y-x for x,y in zip(u,v,strict=True)]
    return g[0]+min(g[1:5])+min(g[5:9])>=0
def read(path):
    def unique(pairs):
        assert len(pairs)==len(dict(pairs))
        return dict(pairs)
    payload=path.read_bytes()
    print('sha256',sha256(payload).hexdigest(),path.name)
    return json.loads(payload,object_pairs_hook=unique)
def decode(doc,raw):
    f,m,l=doc['layers']
    assert [len(x)for x in (f,m,l)]==[126,179,W]
    cols=[{}for _ in l]
    for s,row in enumerate(m):
        for c,h in enumerate([row['next_skip'],*row['next_read']],-1):
            for i,z in h.items():
                assert Q(z)>0
                cols[int(i)][s,c]=Q(z)
    assert all(cols)
    law=[{}for _ in l]
    for i,row in enumerate(l):
        for c,h in enumerate([row['skip'],*row['read']],-1):
            for j,z in h.items():
                assert Q(z)>0
                law[i][c,int(j)]=(Q(z),*zero[1:])
    for w,i,c,j,*z in raw:
        assert w==1 and len(z)==8
        k=c,j
        assert k in law[i] and not any(law[i][k][1:])
        v=(law[i][k][0],*map(Q,z))
        assert not sum(v[1:5]) and not sum(v[5:]) and any(v[1:]) and le(zero,v)
        law[i][k]=v
    return doc,cols,law
def load(prefix):
    return decode(read(Path(str(prefix)+'.json')),read(Path(str(prefix)+'-axes.json')))
def observe(law):
    out={}
    for i,row in enumerate(law):
        if not any(any(v[1:])for v in row.values()):continue
        obs=[]
        for c in alphabet:
            y={j:plus(row.get((-1,j),zero),row.get((c,j),zero))for b,j in row if b in (-1,c)}
            assert tuple(map(sum,zip(*y.values(),strict=True)))==(1,*zero[1:])
            obs.append(y)
        out[i]=obs
    return out
def metric(obs):
    out={}
    for i,law in obs.items():
        p,q=[max(sum(max(0,v[s]-v[t])for v in row.values())
                 for row in law for s,t in permutations(range(k,k+4),2)) for k in (1,5)]
        assert bool(p)!=bool(q)
        out[i]=(p,q)
    assert len(out)==22 and sum(bool(p)for p,q in out.values())==14
    return out
def changed(obs,i,j):
    return {(c,k,a,b) for c,row in enumerate(obs[i])for k,v in row.items()
            for a,b in permutations(range(j,j+4),2) if v[a]>v[b]}
def massratio(ends):
    (L,T,A),(R,V,B)=ends
    assert L['layers'][0]==R['layers'][0]
    assert all((u['read'],u['skip'])==(v['read'],v['skip']) for u,v in
               zip(L['layers'][1],R['layers'][1],strict=True))
    out=[Q(1)]*W
    changes=[]
    for i in range(W):
        if A[i]==B[i]:continue
        assert T[i].keys()==V[i].keys()
        e=next(iter(T[i]))
        r=V[i][e]/T[i][e]
        assert r>0 and all(r*t==V[i][k]for k,t in T[i].items())
        out[i]=r
        changes.append(i)
    print('PASS proportional columns for all distinct laws',len(changes),[(i,str(out[i]))for i in changes])
    assert {186,187}.isdisjoint(changes)
    return out
def minima(ends):
    n=0
    for i in range(W):
        for v in combinations_with_replacement(alphabet,4):
            rows=[[z[i].get((c,combo(v,c)),zero)for c in alphabet]for _,_,z in ends]
            c=min(alphabet,key=lambda c:sum(row[c][0]for row in rows))
            assert all(le(row[c],w)for row in rows for w in row)
            n+=1
    assert n==13160
    print('PASS simultaneous preparation minima for both endpoints and all inputs',n)
def recover(sample,d):
    # Recover h and Q from raw transition probabilities and read minima.
    doc,T,Z=sample
    let=set(range(1,5)); K={1:44,2:33,3:26,4:20}
    def prep(i,j,s,c):
        v=[0,0,*sorted(let-{i,j})]
        def branch(l):
            return min(value(Z[l].get((u,combo(v,u)),zero),s-1,0)for u in alphabet)
        return 69*sum(T[l][K[i]+1,c]*branch(l)for l in range(W)if (K[i]+1,c)in T[l])
    x=5-d
    a=1-x/2
    b=1-2*x
    h=Q(3,2)
    R=[[[1,0,0],[x,h-x/2,h-x/2],[0,h,h],[0,h,h]],
       [[0,Q(1,2),Q(1,2)],[1+x,a,a],[h,0,h],[h,0,h]],
       [[1,0,0],[2+x,0,1-x],[1+h*x,a,b+x],[1-h*x,2+x/2,x]],
       [[1,0,0],[2+x,1-x,0],[1-h*x,2+x/2,x],[1+h*x,a,b+x]]]
    for s in sorted(let):
        H=[[prep(i,j,s,-1)for j in sorted(let-{i})]for i in sorted(let)]
        Qs=[[prep(i,j,s,i)for j in sorted(let-{i})]for i in sorted(let)]
        assert Qs==R[s-1],Qs
        y=[0,0,-1-h*x,1+h*x][s-1]
        assert H==[[3,4+y,4-y],[3-x,3+x/2,3+x/2],[3,3,3],[3,3,3]]
    print('PASS read back all H,u on raw h,Q in the second arc, constant H12 and two moving positions')
def endpoints(tail):
    if tail:
        return (Q(19,4),Q(5)),[here/n for n in ('square-19_4-2_5-38_11','square-5-2_5-5')]
    return (Q(9,2),Q(5)),[U/'shorter-q'/n for n in ('eightC-9-2','eightC-5')]
def target(tail,d):return (17/d-3 if tail else Q(15,2)/d-1),3/(150-4*d)
def certify(tail):
    dom,names=endpoints(tail)
    lo,hi=dom
    print('SEGMENT',lo,hi,'tail',tail)
    ends=[load(name)for name in names]
    ratio=massratio(ends)
    minima(ends)
    maps=[observe(z) for _,_,z in ends]
    left,right=map(metric,maps)
    assert left.keys()==right.keys()
    for i in sorted(left):
        p,q=left[i]
        j=int(bool(q))
        r=ratio[i]
        assert not right[i][1-j]
        assert changed(maps[0],i,1+4*j)&changed(maps[1],i,1+4*j)
        x,y=left[i][j],right[i][j]
        a,b=(150-4*lo,150-4*hi)if j else dom
        g,h=a*target(tail,lo)[j],b*target(tail,hi)[j]
        gaps=g-a*x,r*(g-a*y)+h-b*x,r*(h-b*y)
        assert min(gaps)>=0,(i,gaps)
        print('TV coefficient gaps',i,'pq'[j],*(str(v)for v in gaps))
    for k in ([3,4]if tail else [2,3,4]):
        l=170+5*(k-1)
        assert ratio[l]==hi/lo
        Wk=index[tuple([0,0]+[v for v in range(1,5)if v!=k])]
        for z,d in zip(maps,dom,strict=True):
            for t in (({3,4}if tail else {2,3,4})-{k}):
                assert z[l][1][Wk][k]-z[l][1][Wk][t]==target(tail,d)[0]
    for i in (172,177,182):
        assert ratio[i]==(150-4*hi)/(150-4*lo)
        assert left[i][1]==target(tail,lo)[1]
        for c in alphabet:
            x,y=[z[i][c]for z in maps]
            for k in x.keys()|y.keys():
                assert all(a==ratio[i]*b for a,b in zip(x.get(k,zero)[5:],y.get(k,zero)[5:],strict=True))
    print('PASS 66 nonnegative gaps, 22 noncancelling labels, exact p-events and 3 exact q-columns')
    if tail:
        for d,entry in zip(dom,ends,strict=True):recover(entry,d)
    return dom,ends,ratio
def build(d,certificate):
    (lo,hi),ends,rr=certificate
    assert lo<=d<=hi
    B=(d-lo)/(hi-lo)
    A=1-B
    (L,T,X),(R,V,Y)=ends
    result=deepcopy(L)
    _,m,z=result['layers']
    for row in m:
        row['next_skip']={}
        row['next_read']=[{}for _ in alphabet]
    axes=[]
    for i in range(W):
        for s,c in sorted(T[i].keys()|V[i].keys()):
            v=A*T[i].get((s,c),0)+B*V[i].get((s,c),0)
            if v:(m[s]['next_skip']if c<0 else m[s]['next_read'][c])[str(i)]=str(v)
        z[i]={'skip':{},'read':[{}for _ in alphabet]}
        b=B*rr[i]
        for c,h in sorted(X[i].keys()|Y[i].keys()):
            k=c,h
            v=tuple((A*x+b*y)/(A+b)for x,y in zip(X[i].get(k,zero),Y[i].get(k,zero),strict=True))
            if v[0]:(z[i]['skip']if c<0 else z[i]['read'][c])[str(h)]=str(v[0])
            if any(v[1:]):axes.append([1,i,c,h,*map(str,v[1:])])
    if d in (lo,hi):assert decode(result,axes)==ends[int(d==hi)]
    return result,axes
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--all',action='store_true')
    modes.add_argument('--affine',metavar='D')
    modes.add_argument('--emit',nargs=3,metavar=('D','P','Q'))
    a=parser.parse_args()
    output=a.affine or a.emit
    with (redirect_stdout(sys.stderr) if output else nullcontext()):
        if output:
            try:d=Q(a.affine if a.affine else a.emit[0])
            except (ValueError,ZeroDivisionError):parser.error('expected rational D')
            if not Q(9,2)<=d<=5:parser.error('expected 9/2 <= D <= 5')
            intervals=[d>Q(19,4)]
        else:intervals=[False,True]
        checker=runpy.run_path(str(U/'read-joint89'/'verify.py'))['verify']
        for tail in intervals:
            cert=certify(tail)
            lo,hi=cert[0]
            tests=[d]if output else [lo,lo+(hi-lo)/17,(lo+hi)/2,hi-(hi-lo)/11,hi]
            if not output and tail:tests.extend((Q(99,20),Q(24,5)))
            for t in tests:
                doc,axes=build(t,cert)
                x=decode(doc,axes)
                if tail:recover(x,t)
                costs=metric(observe(x[2]))
                p,q=map(max,zip(*costs.values(),strict=True))
                assert (p,q)==target(tail,t)
                print('PASS d Lp Lq L',t,p,q,max(p,q),flush=True)
                if output or a.all or t in (lo,hi):checker(doc,axes,p,q)
        if a.affine:raw=(json.dumps([doc,axes],sort_keys=True,separators=(',',':'))+'\n').encode()
        elif a.emit:
            sec=runpy.run_path(str(U.parent/'constrained'/'section.py'))
            try:p,q=map(sec['vector'],a.emit[1:])
            except argparse.ArgumentTypeError as e:parser.error(str(e))
            vec={(t,l,c,j):tuple(map(Q,v)) for t,l,c,j,*v in axes}
            raw=sec['normalize'](sec['lift'](doc,vec,p,q))
            sec['verify'](raw,p,q,188)
    if output:sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
