"""Section 7. Exact checks directly from the three JSON files, plus static191.json.
No project code, history files, solvers, network or worker processes.
Run with nice -n 15 python3 -IBS route-review/check.py.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations as choose, combinations_with_replacement, product
from hashlib import sha256
from collections import defaultdict
import json,sys,platform
assert __debug__
root=Path(__file__).resolve().parents[1]
def unique(entries):
    assert len(entries)==len(dict(entries))
    return dict(entries)
def load(name):
    raw=(root/name).read_bytes()
    print(name,sha256(raw).hexdigest())
    return json.loads(raw,object_pairs_hook=unique)
I=(1,2,3,4)
C=(0,*I)
Y=[''.join(t) for t in combinations_with_replacement('01234',5)]
abc='01234'
U=[abc.replace(str(i),'') for i in C]
K=[0,45,34,27,21]
X={i:(K[i],-1) for i in I}
A={i:(K[i]+1,0) for i in I}
M={i:(K[i]-1,-1) for i in I}
Q={i:(K[i],i) for i in I}
R={i:(K[i],i%4+1) for i in I}
S={i:(-1,'0'+U[i]) for i in I}
E={i:{j:(-2,'0'+U[i].replace(str(j),'')) for j in I if i!=j} for i in I}
H={i:{S[i],(-2,U[i]),*E[i].values()} for i in I}
units=set.union(*H.values())
edges={E[i][j] for i,j in choose(I,2)}
base=[(75,i) for i in I]+[(132+2*i,-1) for i in I]+[(22,4),(75,-1)]
ordinary=base+[(K[i]-1,i) for i in I]
def elim(v,basis):
    z={k:F(x) for k,x in v.items() if x}
    while z:
        a=max(z)
        t=z.pop(a)
        if a not in basis:
            basis[a]={k:x/t for k,x in z.items()}
            return
        for k,r in basis[a].items():
            val=z.get(k,0)-t*r
            if val:z[k]=val
            else:z.pop(k,None)
def rank(rows):
    basis={}
    for v in rows:elim(v,basis)
    return len(basis)
def add(a,b,m=1):
    for k,x in b.items():
        val=a.get(k,0)+m*x
        if val:a[k]=val
        else:a.pop(k,None)
    return a
def delta(a,b):
    return add(a.copy(),b,-1)
def pure(z):return (-1,abc) not in z and all(c<0 for c,v in z)
def mass(z):
    totals=[sum(x for (c,v),x in z.items() if c<0 or c==d) for d in C]
    assert len(set(totals))==1 and min(z.values())>0
    return totals[0]
def assert_common_minimizer(supp):
    for c,v in supp:
        if c==0:assert any((d,v) not in supp for d in I)
def decode_labels(raw):
    labels={}
    for j,w in raw.items():
        z={}
        for (c,y),x in w.items():
            ans=Y[y]
            if c>=0:
                assert str(c) in ans
                ans=ans.replace(str(c),'',1)
            z[c,ans]=x
        for v in [v for c,v in z if c==0]:
            m=min(z.get((c,v),0) for c in C)
            if m:
                z[-2,v]=m
                for c in C:z[c,v]-=m
        labels[j]={k:x for k,x in z.items() if x}
        assert mass(labels[j])==1
    return labels
def expand(T,L):
    B={}
    for a,t in T.items():
        z={}
        for l,w in t.items():add(z,L[l],w)
        assert mass(z)==sum(t.values())
        B[a]=z
    assert set(L)==set().union(*T.values())
    return B
def get(doc,axes,a=0,b=0):
    first,middle,last=doc['layers']
    assert [len(z) for z in (first,middle,last)]==[126,179,191]
    T=defaultdict(dict)
    raw=defaultdict(dict)
    for m,rows,prefix in [(0,middle,'next_'),(1,last,'')]:
        for i,row in enumerate(rows):
            for c,y in enumerate([row[prefix+'skip'],*row[prefix+'read']],-1):
                for key,x in y.items():
                    j=int(key)
                    val=F(x)
                    if (m,i,c,j) in axes:
                        ax=axes[m,i,c,j]
                        val+=ax[a-1]+ax[b+3]
                    assert val>=0
                    if val:
                        if m:raw[i][c,j]=val
                        else:T[i,c][j]=val
                if m==0:
                    match=row['skip'] if c==-1 else row['read'][c]
                    assert sum(T.get((i,c),{}).values())==sum(map(F,match.values()))
    L=decode_labels(raw)
    assert len(T)==1049 and len(L)==191
    assert all(sum(T.get((i,-1),{}).values())+sum(T.get((i,c),{}).values())==1 for i,c in product(range(179),C))
    return T,L,expand(T,L)
def check_roots(B):
    good={k:z for k,z in B.items() if pure(z) and k not in X.values()}
    assert len(good)==922 and rank(good.values())==160
    part={k:z for k,z in good.items() if not set(S.values())&z.keys() and all(len(z.keys()&h)<=1 for h in H.values())}
    assert len(part)==838 and rank(part.values())==156
    for i,j in choose(I,2):assert H[i]&H[j]=={E[i][j]}
    for i in I:
        assert S[i] in good[A[i]] and good[A[i]].keys()<=H[i]
        for j,k in E[i].items():
            assert any(S[i] in z and k not in z for z in good.values())
    w=load('robust-routes.json')
    assert len(w)==len(units)==14 and {(e,f) for e,f,rows in w}==units
    lens=[]
    for e,f,rows in w:
        assert len(rows)==7
        used=set()
        for row in rows:
            val={}
            for s,c,t in row:
                assert (s,c) not in used and F(t)
                used.add((s,c))
                add(val,good[s,c],F(t))
            assert val=={(e,f):F(1)}
            lens.append(len(row))
    print('PASS 922/160, 838/156, four anchors, 12 exclusions, 98 disjoint-within-coordinate identities, lengths',min(lens),max(lens))
    return good
def at_vertex(h,j,T,L,B,baseline):
    assert {k:z for k,z in B.items() if pure(z) and k not in X.values()}==baseline
    assert len({k for k,z in B.items() if pure(z)})==926
    assert set().union(*(row.keys() for k,row in T.items() if k not in X.values()))==set(L)
    assert sum(map(pure,L.values()))==160
    assert all(not edges&z.keys() for z in (B[a] for a in ordinary))
    cov=lambda z:{k:x for k,x in z.items() if k[0]>=0 or k==(-1,abc)}
    assert rank([cov(B[a]) for a in base])==rank([cov(B[a]) for a in ordinary])==6
    m=F(4,123)
    r=F(2,69)
    for i in I:
        xi=B[X[i]]
        assert xi.keys()<=H[i] and xi[S[i]]==xi[-2,U[i]]==F(2,23) and mass(xi)==F(8,23)
        assert B[R[i]].get((0,U[i]),0)==r*int(i==1)
        assert (-1,abc) not in B[R[i]] and (-1,abc) not in B[M[i]]
        assert {k for k in B[M[i]] if k[0]<0}<=H[i]
        assert B[R[i]][i,U[i]]==r and B[Q[i]][i,U[i]]==3*r/4
        assert (0,U[0]) not in B[Q[i]]
        for k in (R[i],Q[i]):
            assert all(not set(E[t].values())<=B[k].keys() for t in I)
        assert not B[Q[i]].keys()&set(E[i].values())
        for t,e in E[i].items():
            v=e[1]
            assert B[M[i]].get((i,v),0)==m*int(h in (i,t))
            assert B[R[i]].get((t,v),0)==B[Q[i]].get((t,v),0)==r*int(h in (i,t))
            k,=[l for l in L if L[l]=={e:F(1)}]
            assert T[X[i]].get(k,0)==xi.get(e,0)
        if h==1 and i!=1:
            for t in I:
                v=E[1][t][1] if t!=1 else None
                if t!=1:assert (t,v) not in B[Q[i]]
                if t not in (1,i):assert (1,v) not in B[Q[i]]
def compressed(h,T,L,B):
    # Independent 190 factorization. Remove four full branches and insert
    # three shared responses. Only unit vectors and four deterministic
    # off-diagonal responses are needed for the leftover parts.
    D={2,3,4} if h==1 else {h}
    W=set(I)-D
    removed={M[j] for j in W}|{Q[i] for i in D}
    ids=set()
    for a in removed:
        idx,=T[a]
        ids.add(idx)
    assert len(ids)==4 and all(not row.keys()&ids for a,row in T.items() if a not in removed)
    newT={a:t for a,t in T.items() if a not in removed}
    newL={k:w for k,w in L.items() if k not in ids}
    m=F(4,123)
    r=F(2,69)
    for j,i in sorted(product(W,D)):
        unit={(c,U[j] if c==i else E[i][j][1]):F(1) for c in C}
        if h!=1:unit={(c,v):x/m for (c,v),x in B[M[j]].items() if c>=0}
        assert mass(unit)==1
        newL['share',j,i]=unit
    assert len(newL)==190 and sum(map(pure,newL.values()))==160
    for a in removed:
        rem=B[a].copy()
        t={}
        def take(k,x):
            assert k not in t and x>0
            t[k]=x
            add(rem,newL[k],-x)
            assert all(y>0 for y in rem.values())
        if a in M.values():
            j,=[j for j in W if M[j]==a]
            for i in D:take(('share',j,i),m)
        else:
            i,=[i for i in D if Q[i]==a]
            need={(c,v):x/r for (c,v),x in B[R[i]].items() if c>=0}
            k,=[k for k,w in L.items() if w==need]
            take(k,3*r/4)
            for j in W:take(('share',j,i),r/4)
        for key in list(rem):
            if key[0]<0:
                k,=[k for k,w in L.items() if w=={key:1}]
                take(k,rem[key])
        for j in I:
            if (0,U[j]) not in rem:continue
            f=lambda c:(1 if c==0 else 0) if j==1 else (1 if c==j else j)
            y={(c,U[f(c)]):F(1) for c in C}
            k,=[k for k,w in L.items() if w==y]
            take(k,rem[0,U[j]])
        assert not rem
        newT[a]=t
    assert expand(newT,newL)==B
    return newT,newL
def stars():
    for h in I:
        nbs={j:set(I)-{h} if j==h else {h} for j in I}
        opts=[]
        for bits in product((0,1),repeat=3):
            D={i for i,b in zip(I[1:],bits) if b}
            need={j:len(z&D)+bool(z-D) for j,z in nbs.items()}
            bound=12+4-len(D)+sum(need.values())
            assert bound>=19
            if bound==19:
                if h==1:assert D=={2,3,4} and need[1]==3
                else:assert h in D and all(need[j]==1 for j in nbs[h])
                opts.append(sorted(D))
        assert opts
        print('PASS h',h,'D',opts)
def directions(allX):
    z0=allX[4,4]
    diff={}
    for i in I:
        diff[i]=[]
        for j,e in E[i].items():
            def at(a,b):return allX[a,b][i].get(e,0)
            for a,b in product(I,repeat=2):
                assert at(a,b)==at(a,4)+at(4,b)-at(4,4)
                opposite=allX[a,b][j].get(e,0)-z0[j].get(e,0)
                assert at(a,b)-at(4,4)+opposite==-F(2,69)*(int(a in (i,j))-int(4 in (i,j)))
            u=[at(a,4)-at(4,4) for a in I[:3]]+[at(4,b)-at(4,4) for b in I[:3]]
            assert any(u[3:])
            diff[i].append(dict(enumerate(u)))
    for n in I:
        full=set()
        q=set()
        for ix in choose(I,n):
            v=[w for i in ix for w in diff[i]]
            full.add(rank(v))
            q.add(rank([{k:x for k,x in w.items() if k>=3} for w in v]))
        assert full=={min(2*n,6)} and q=={min(2*n,3)}
        print('PASS subsets of size',n,'full rank',*full,'fixed p rank',*q)
def main():
    print(sys.version,platform.system(),platform.release(),platform.machine())
    doc=load('critique30/affine191.json')
    axes={}
    for a,b,c,d,*v in load('critique30/affine191-axes.json'):
        k=a,b,c,d
        assert k not in axes and a in (0,1)
        layer=doc['layers'][1+a][b]
        prefix='' if a else 'next_'
        assert str(d) in (layer[prefix+'skip'] if c==-1 else layer[prefix+'read'][c])
        v=list(map(F,v))
        assert len(v)==8 and sum(v[:4])==sum(v[4:])==0 and any(v)
        axes[k]=v
    assert {d for a,b,c,d in axes if not a}.isdisjoint(b for a,b,c,d in axes if a)
    assert {(b,c) for a,b,c,d in axes if not a}==set(X.values())
    assert len([1 for a,b,c,d in axes if not a])==12
    ref=None
    allX={}
    union=defaultdict(set)
    for h in I:
        T0=L0=B0=None
        tv=set()
        lv=set()
        full_support=defaultdict(set)
        all_dest=defaultdict(set)
        for j in I:
            T,L,B=get(doc,axes,h,j)
            if ref is None:
                ref=check_roots(B)
                same={k:B[k] for k in ordinary}
            assert same=={k:B[k] for k in ordinary}
            at_vertex(h,j,T,L,B,ref)
            allX[h,j]={i:B[X[i]] for i in I}
            for k,w in [*B.items(),*L.items()]:union[k].update(w)
            tn,ln=compressed(h,T,L,B)
            for k,w in ln.items():full_support[k].update(w)
            for k,t in tn.items():all_dest[k].update(t)
            if T0 is None:T0,L0,B0=tn,ln,B
            assert T0.keys()==tn.keys() and L0.keys()==ln.keys()
            tv.update(k for k,w in tn.items() if T0[k]!=w)
            lv.update(k for k,w in ln.items() if L0[k]!=w)
            for i in I:
                assert B[R[i]]==B0[R[i]] and B[Q[i]]==B0[Q[i]]
                dy=delta(B[M[i]],B0[M[i]])
                dx=delta(B[X[i]],B0[X[i]])
                assert not add(dy,dx,F(46,41))
        assert tv==set(X.values())|{M[i] for i in ({1} if h==1 else set(I)-{h})}
        assert not any(lv&all_dest[k] for k in tv)
        for supp in full_support.values():assert_common_minimizer(supp)
        print('PASS 190 reconstruction at h',h,'all four q vertices, variable rows',len(tv),sorted(tv))
    for supp in union.values():assert_common_minimizer(supp)
    print('PASS global common minimizers, 1049 branches and 191 terminal responses')
    print('PASS all 14 ordinary rows independent of both parameters, all have zero P_V, projection rank 6')
    print('PASS 16 vertices, all star / rho / support tests, 41*dM=-46*dX, all original labels survive deletion of X')
    stars()
    directions(allX)
    T,L,B=get(load('static191/static191.json'),{})
    clean=[r for r in B.values() if pure(r)]
    assert len(clean)==926 and rank(clean)==160
    assert sum(map(pure,L.values()))==160
    print('PASS static191 center, rank 160 on 926 pure branches, 160 pure labels out of 191')
    print('PASS all exact checks')
if __name__=='__main__':main()
