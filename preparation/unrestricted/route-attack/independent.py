"""Independent exact check of the finite inputs and generic q-edge prices.
Runs on one CPU by nice -n 15 python3 -IBS independent.py.
No external packages, numerical optimizers, or other project scripts.
"""
from pathlib import Path
import collections, json, hashlib, itertools, os, platform, sys
from fractions import Fraction as F
if not __debug__: raise RuntimeError('Assertions must be enabled')
top=Path(__file__).resolve().parents[1]
def read(path,mode=True):
    data=(top/path).read_bytes()
    print(path,hashlib.sha256(data).hexdigest())
    def pairs(xs):
        assert len(dict(xs))==len(xs)
        return dict(xs)
    if mode: return json.loads(data,object_pairs_hook=pairs)

print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0], 'nice',os.nice(0) if hasattr(os,'nice') else 'n/a')
read('width.tex',False)
read('addenda/switching.tex',False)
base=read('critique30/affine191.json')['layers']
changes=read('critique30/affine191-axes.json')
cert=read('route-review/subsets/robust11.json')
I=(1,2,3,4)
C=(0,)+I
Y=[''.join(x) for x in itertools.combinations_with_replacement('01234',5)]
u='01234'
U={i:u.replace(str(i),'') for i in C}
S={i:(-1,'0'+U[i]) for i in I}
E={(i,j):(-2,'0'+U[i].replace(str(j),'')) for i,j in itertools.permutations(I,2)}
V=set(E.values())
H={i:{S[i],(-2,U[i])}|{E[i,j] for j in I if j!=i} for i in I}
allH=set.union(*H.values())
T={'000'+str(i) for i in I}
s=dict(zip(I,[44,33,26,20]))
X={i:(s[i]+1,-1) for i in I}
A={i:(s[i]+2,0) for i in I}
M={i:(s[i],-1) for i in I}
N={i:(s[i],0) for i in I}
P={i:(s[i]+1,0) for i in I}
Q={i:(s[i]+1,i) for i in I}
R={i:(s[i]+1,1+i%4) for i in I}
fullset=set(M.values())|set(N.values())|{(s[i]+1,c) for i in I for c in C}
special14=[(75,i) for i in I]+[(132+2*i,-1) for i in I]+[(22,4),(75,-1)]+[(s[i],i) for i in I]
diag4=list(zip([119,129,132,141],I))
f,g,tau=F(4,123),F(2,69),F(41,184)
assert tau*f==g/4
coeff={}
for block, (prefix,rows) in enumerate([('next_',base[1]),('',base[2])]):
    for i,r in enumerate(rows):
        for c,vals in enumerate([r[prefix+'skip']]+r[prefix+'read'],-1):
            for j,v in vals.items():
                coeff[block,i,c,int(j)]=[F(v)]*16
assert len(changes)==len({tuple(z[:4]) for z in changes})
for b,i,c,j,*a in changes:
    assert len(a)==8
    if b==0:assert (i,c) in X.values() and j<171
    if b==1:assert i>=171
    vals=coeff[b,i,c,j]
    for k in range(16):
        vals[k]+=F(a[k//4])+F(a[4+k%4])
assert all(min(v)>=0 for v in coeff.values())
def clean(d):
    return {k:x for k,x in d.items() if x}
def combine(pairs):
    out=collections.defaultdict(F)
    for w,row in pairs:
        assert isinstance(w,(F,int))
        for a,b in row.items():
            assert isinstance(b,(F,int))
            out[a]+=w*b
    return clean(out)
def split(row):
    # Extract the actual prepared mass directly from the *aggregated* joint law.
    ans=collections.defaultdict(F)
    for (c,a),v in row.items():
        w=Y[a]
        if c<0:
            ans[c,w]+=v
        else:
            assert str(c) in w
            ans[c,w.replace(str(c),'',1)]+=v
    for v in [v for c,v in ans if c==0]:
        p=min(ans.get((c,v),0) for c in C)
        if p:
            ans[-2,v]=p
            for c in C:ans[c,v]-=p
    return clean(ans)
def wt(row):
    v=[sum(x for (a,b),x in row.items() if a<0 or a==c) for c in C]
    assert len(set(v))==1 and min(row.values())>0
    return v[0]
def expand(k):
    routes=collections.defaultdict(dict)
    outputs=collections.defaultdict(dict)
    for (b,i,c,j),v in coeff.items():
        if v[k]:
            if b==0:routes[i,c][j]=v[k]
            else:outputs[i][c,j]=v[k]
    labels={j:split(r) for j,r in outputs.items()}
    assert len(routes)==1049 and len(outputs)==191
    assert all(wt(r)==1 for r in labels.values())
    ans={}
    for b,t in routes.items():
        ans[b]=split(combine((w,outputs[j]) for j,w in t.items()))
        assert ans[b]==combine((w,labels[j]) for j,w in t.items())
        assert wt(ans[b])==sum(t.values())
    return ans,routes,labels
def constant_zero(rows):
    for k in rows[0]:
        allowed=set().union(*(row[k] for row in rows))
        assert not any(all((j,v) in allowed for j in C) for c,v in allowed if c==0)
def pure(r):return not any(c>=0 or v==u for c,v in r)
def matbasis(rows):
    piv={}
    selected=[]
    for b,r in rows.items():
        row=r.copy()
        while row:
            a=min(row)
            if a not in piv:
                piv[a]={k:v/row[a] for k,v in row.items()}
                selected.append(b)
                break
            row=combine([(1,row),(-row[a],piv[a])])
    return selected
def rank(rows):return len(matbasis(rows))
def Fpart(r):return {(a,b):v for (a,b),v in r.items() if a>=0}
def Ppart(r):return {(a,b):v for (a,b),v in r.items() if a<0 and b!=u}
def nonpure(r):return {(a,b):v for (a,b),v in r.items() if a>=0 or b==u}
def diag(r):return {i:r[i,U[i]] for i in C if (i,U[i]) in r}
def at(r,c):return {v for a,v in r if a==c}
def m(b,i,j):return 123*b[M[i]].get(E[i,j],0)
def v_u(b,i,j):return b[X[i]].get(E[i,j],0)
pts=list(itertools.product(I,I))
tables={p:expand(k) for k,p in enumerate(pts)}
rows={p:x[0] for p,x in tables.items()}
G=rows[1,1]
constant_zero(list(rows.values()))
constant_zero([t[2] for t in tables.values()])
for (h,z),(b,t,l) in tables.items():
    assert set(b)==set(G)
    assert all(wt(b[a])==wt(G[a]) for a in b)
    for a,r in b.items():
        assert r==combine([(1,rows[h,1][a]),(1,rows[1,z][a]),(-1,G[a])])
    for a,r in t.items():
        if a not in X.values():assert r==tables[1,1][1][a]
    assert all(l[i]==tables[1,1][2][i] for i in range(171))
print('PASS: all 16 tables, 1049 routes, 191 labels, full affine split and common zeros')
for h in I:
    print('center',h)
    for i in I:
        print(' '.join(str(i)+str(j)+'=['+','.join(str(m(rows[h,z],i,j)) for z in I)+']' for j in I if j!=i))
fixed={a:r for a,r in G.items() if pure(r) and a not in X.values()}
assert len(fixed)==922 and rank(fixed)==160
restricted={a:r for a,r in fixed.items() if not set(S.values())&set(r) and all(len(H[i]&set(r))<=1 for i in I)}
assert len(restricted)==838 and rank(restricted)==156
for i in I:
    assert set(G[A[i]])<=H[i] and S[i] in G[A[i]]
    for j in I:
        if j==i:continue
        assert any(S[i] in r and E[i,j] not in r for r in fixed.values())
assert len(cert)==len(allH)==14 and {(c,v) for c,v,_ in cert}==allH
for c,v,eqs in cert:
    assert len(eqs)==11
    branches=[(s0,a) for eq in eqs for s0,a,_ in eq]
    assert len(branches)==len(set(branches))
    for eq in eqs:
        assert combine((F(x),fixed[s0,a]) for s0,a,x in eq)=={(c,v):1}
print('PASS: 922/160, 838/156, missing-edge witnesses, 14x11 disjoint identities')
ordinary={a:nonpure(r) for a,r in G.items() if not pure(r) and a not in fullset}
off={a:r for a,r in ordinary.items() if not diag(r)}
assert len(ordinary)==95 and len(off)==87
assert all(v in U.values() for r in ordinary.values() for c,v in r if c>=0)
assert rank({a:diag(ordinary[a]) for a in diag4})==4
assert all(at(ordinary[a],0)=={U[0]} for a in diag4)
assert rank(off)==6
for rep in range(3):
    chosen=matbasis(off)
    print('Independent projected basis',rep+1,chosen)
    assert len(chosen)==6
    for a in chosen:del off[a]
L14={a:ordinary[a] for a in special14}
assert rank(L14)==6
E1=ordinary[75,1]
restricted14={a:{k:x for k,x in r.items() if k not in E1} for a,r in L14.items()}
assert rank(restricted14)==5
E2=ordinary[75,2]
assert set(E1)-set(E2)
scaledB1=combine([(F(41,112),ordinary[s[1],1])])
assert combine([(1,E1),(1,scaledB1)])==combine([(1,E2),(F(41,112),ordinary[s[2],2])])
assert wt(Fpart(E2))==wt(Fpart(scaledB1)) and Fpart(E2)!=Fpart(scaledB1)
print('PASS: 14-row rank 6, restriction outside E1 rank 5, E1/E2 disjoint labels and dominance contradiction')
def zed(i,h):
    return {(c,U[1] if c==i else E[i,h][1]):1 for c in C}
def common_decomp(r):
    # Return coefficients on the 171 fixed labels for Q residuals, using exact signatures.
    basis=tables[1,1][2]
    inv={tuple(sorted(basis[j].items())):j for j in range(171)}
    assert len(inv)==171
    coef={}
    for k,v in r.items():
        if k[0]<0:coef[inv[((k,1),)]]=v
    for i in I:
        if (0,U[i]) in r:
            z={(c, U[1] if c==0 else U[0]) for c in C} if i==1 else {(c,U[1] if c==i else U[i]) for c in C}
            coef[inv[tuple(sorted((k,1) for k in z))]]=r[0,U[i]]
    assert min(coef.values())>0
    assert combine((x,basis[j]) for j,x in coef.items())==r
    return coef
residuals={}
for (h,z),b in rows.items():
    assert all(b[a]==G[a] for a in fixed.keys()|ordinary.keys())
    assert all(b[a]==rows[h,1][a] for a in b if a not in X.values() and a not in M.values() and a not in fullset)
    assert all(not V&set(b[a]) for a in special14)
    removed={M[i] for i in I}|{Q[i] for i in I[1:]}
    origT,origL=tables[h,z][1:]
    drop=set().union(*(origT[a] for a in removed))
    assert len(drop)==7 and min(drop)>=171
    remaining=set().union(*(origT[a] for a in b.keys()-removed))
    assert len(remaining)==184 and remaining.isdisjoint(drop)
    for i in I:
        mi,ni,pi,qi,ri,xi=[b[key[i]] for key in (M,N,P,Q,R,X)]
        inc={E[i,j] for j in I if j!=i}
        neigh=set(I)-{h} if i==h else {h}
        assert set(Ppart(mi))<=inc|{S[i]} and mi[S[i]]==F(18,123)
        assert (-1,u) not in mi and (-1,u) not in ri
        assert set(xi)<=H[i] and xi[S[i]]==xi[-2,U[i]]==F(2,23) and wt(xi)==F(8,23)
        assert set(Ppart(qi))<=allH and not inc&set(qi)
        assert all(qi[e]==F(2,23) for e in V-inc)
        assert V&set(ri)<=inc and (0,U[0]) not in qi and (0,U[i]) not in qi
        if h==i==3:assert S[1] not in qi and S[2] not in qi
        assert wt(Fpart(mi))==f*len(neigh) and wt(Fpart(ri))==g
        assert diag(qi)=={i:3*g/4} and diag(ri)=={i:g} and diag(ni).keys()=={i}
        assert at(ni,i)==at(ri,i)=={U[i]} and ri.get((0,U[i]),0)==g*(i==1)
        assert at(pi,i) and at(pi,i)<=T and any(v in T for c,v in Fpart(ni))
        assert not any(v in T for r in (mi,qi,ri) for c,v in Fpart(r))
        assert not diag(mi) and not diag(pi)
        assert all(v in T|{U[i]} for c,v in Fpart(pi))
        assert any(v==U[i] for c,v in Fpart(pi))
        assert all((-2,v) in inc or v in U.values() for c,v in Fpart(qi))
        assert all((-2,v) not in V for v in at(qi,i))
        assert all((-2,v) in inc or v==U[i] for c,v in Fpart(mi))
        assert at(mi,i)=={E[i,j][1] for j in neigh}
        assert qi==rows[h,1][Q[i]] and ri==rows[h,1][R[i]] and Fpart(mi)==Fpart(rows[h,1][M[i]])
        assert not combine([(41,mi),(46,xi),(-41,rows[h,1][M[i]]),(-46,rows[h,1][X[i]])])
        assert sum(m(b,i,j) for j in I if i!=j)==26-8*(h==i)
        assert wt(mi)==F(48,123)
        for j in I:
            if i==j:continue
            w=E[i,j][1]
            assert (j,w) not in mi
            assert mi.get((i,w),0)==f*(j in neigh)
            assert qi.get((j,w),0)==ri.get((j,w),0)==g*(j in neigh)
            assert m(b,i,j)==138*v_u(b,j,i)
            assert m(b,i,j)+m(b,j,i)==18-4*(h in (i,j))
        if i!=1:
            if i==h:
                terms=[(-tau,Fpart(b[M[j]])) for j in I if j!=h]
            else:
                terms=[(-g/4,zed(i,h))]
            rem=combine([(1,qi),(-F(3,4),Fpart(ri)),*terms])
            weights=common_decomp(rem)
            assert residuals.setdefault((i,h==i),weights)==weights
            chosenR=[j for j in remaining if origL[j]==combine([(1/g,Fpart(ri))])]
            assert len(chosenR)==1 and chosenR[0]==175+5*(i-1)
        if i==1 and h==1:
            assert Fpart(mi)==combine((f,zed(j,1)) for j in I[1:])
        assert all(any(origL[j]=={v:1} for j in range(171)) for v in inc)
        assert any(origL[j]=={S[i]:1} for j in range(171))
print('PASS: exact prescribed M,N,P,Q,R,X, 171 common and 13 retained exceptional labels, Q residuals and Z')
def edgevec(h,i,j):
    return [m(rows[h,z],i,j) for z in I]
def dot(x,y):return sum(u*v for u,v in zip(x,y))
orders={(3,2,1,4),(3,4,2,1)}
def certify(order):
    h,l,a,t=order
    r,x,c=edgevec(h,l,h),edgevec(h,l,a),edgevec(h,a,t)
    defect=2 if order in orders else (-8 if (h,l,t,a) in orders else 0)
    # Choose lambda with x_j - c_j - x_k <= defect + lambda (r_j - r_k).
    # All vertex pairs suffice, by convex combination with weights q_j q'_k.
    slopes=[]
    for j,k in itertools.product(range(4),repeat=2):
        excess=x[j]-c[j]-x[k]-defect
        if r[j]>r[k]:slopes.append(excess/(r[j]-r[k]))
    lam=max(slopes,default=F(0))
    assert all(x[j]-c[j]-x[k]<=defect+lam*(r[j]-r[k]) for j,k in itertools.product(range(4),repeat=2))
    if order in orders:assert max(x)<=10
    print('dual', ''.join(map(str,order)), 'D <=', defect,'lambda',lam)
for order in itertools.permutations(I):
    if order[0]!=1:certify(order)
print('PASS: rational dual inequalities on all 18 orders')
def data(h,q):
    return {(i,j):dot(q,edgevec(h,i,j)) for i,j in E}
def dk(h,left,right):
    d=len({j for i,j in E if left[i,j]!=right[i,j]})
    active={j for j in I if j!=h and left[j,h]!=right[j,h]}
    k=len(active)
    assert k in (0,2,3)
    l=next(iter(set(I)-active-{h})) if k==2 else None
    return d,k,l
units={i:tuple(F(i==j) for j in I) for i in I}
def segment(p,q,s):return tuple(x*(1-s)+y*s for x,y in zip(p,q))
def interval(o,z):
    _,l,a,t=o
    return z[l,a]-z[a,t],z[l,a]
for h in I:
    for j,k in itertools.combinations(I,2):
        v,w=data(h,units[j]),data(h,units[k])
        d,kk,l=dk(h,v,w)
        hit=[o for o in orders if (h,l)==o[:2]]
        b=d+(0 if not kk else 1 if h==1 else kk)
        out=''
        if hit:
            ivs=[interval(hit[0],z) for z in (v,w)]
            out='intervals '+' '.join(str(tuple(map(int,z))) for z in ivs)
            gap=max(a for a,b1 in ivs)-min(b1 for a,b1 in ivs)
            assert (gap>0)==((h,j,k)==(3,3,4))
        print('edge h =',h, 'q',str(j)+str(k),'d,k,l,b(endpoints)',d,kk,l,b,out)
for order,q0,q1,factor in [((3,4,2,1),units[4],units[3],2),((3,2,1,4),units[1],segment(units[2],units[3],F(1,2)),3)]:
    h,l,a,t=order
    x0=data(h,q0)
    x1=data(h,q1)
    assert dk(h,x0,x1)==(4,2,l)
    offset=interval(order,x0)[0]
    for s0 in [F(0),F(1,4),F(1,3),F(1,2),F(1)]:
        z=data(h,segment(q0,q1,s0))
        left,right=interval(order,z)
        assert left==offset+2*s0 and right==offset+2*factor*s0
        print('example',order,'s',s0,'interval',str(left),str(right))
    # Exact witness with just two fixed Q indices for the active pair at the endpoints.
    # x - w_at takes the two values alpha and alpha+D0. The ordered weights exchange.
    W=x1[l,a]-x0[l,a]
    D0=x1[l,a]-x0[l,a]-x1[a,t]
    assert D0==2
    for s0 in [F(0),F(1,factor),F(1)]:
        z=data(h,segment(q0,q1,s0))
        y=z[l,a]-x0[l,a]
        swap=y>z[a,t]
        u0=D0 if swap else 0
        w={(l,a):y,(l,t):W-y,(a,l):W-y+D0,(a,t):y-u0,(t,l):y,(t,a):W-y+u0}
        assert all(0<=w[key]<=z[key] for key in w)
        assert all(w[i,j]+w[j,i]==W+D0*({i,j}=={l,a}) for i,j in w)
        masses={i:4+sum(k for (ii,jj),k in w.items() if ii==i) for i in (l,a,t)}
        assert (masses[l],masses[t if swap else a],masses[a if swap else t])==(4+W,4+W+D0,4+W)
        print('endpoint/boundary',order,'s',s0,'swap',swap,'masses[l,a,t]',*[str(masses[i]) for i in (l,a,t)])
print('PASS: q-edge classification, both exceptional families, exact boundary and swap weights')
# Recompose the six new labels and their affected branches directly for mixed
# families and the two exceptional slices. All other routes use retained labels.
prototype=tables[1,1][2]
unitsig={next(iter(v)):j for j,v in prototype.items() if j<171 and len(v)==1 and wt(v)==1}
assert all(k in unitsig for k in allH)
def packed(point,values,weights,mid,extra=False):
    h,q=point
    law={a:combine((q[j-1],rows[h,j][a]) for j in I) for a in set(M.values())|set(Q.values())|set(R.values())|set(X.values())}
    label={j:prototype[j] for j in range(171)}
    out={}
    def add_label(index,resp):
        assert index not in label
        amount=wt(resp)
        label[index]=combine([(F(1)/amount,resp)])
        return amount
    def add_unit(t,coord,coef):
        k=unitsig[coord]
        t[k]=t.get(k,0)+coef
    for i in I:
        out[X[i]]={unitsig[k]:v for k,v in law[X[i]].items()}
        if i!=1:
            val=add_label(('R',i),Fpart(law[R[i]]))
            assert val==g
            t=out[Q[i]]=residuals[i,i==h].copy()
            t['R',i]=3*g/4
            if i!=h:
                z=zed(i,h)
                if h==1 and extra and i==extra[0]:
                    z=combine([(f,z),(1,extra[1])])
                    amount=add_label(mid['z',i],z)
                    t[mid['z',i]]=tau*amount
                else:
                    amount=add_label(mid['z',i],z)
                    assert amount==1
                    t[mid['z',i]]=g/4
    for i in I:
        t=out[M[i]]={}
        add_unit(t,S[i],F(18,123))
        if i==h==1:
            for j in I[1:]:
                t[mid['z',j]]=out[Q[j]][mid['z',j]]/tau
        else:
            z=combine([(1,Fpart(law[M[i]])),(1,{E[ii,j]:w/123 for (ii,j),w in weights.items() if ii==i})])
            t[mid[i]]=add_label(mid[i],z)
            if h!=1 and i!=h:
                out[Q[h]][mid[i]]=tau*t[mid[i]]
        for j in I:
            if i==j:continue
            v=values[i,j]
            w=weights.get((i,j),0)
            assert 0<=w<=v
            add_unit(t,E[i,j],(v-w)/123)
            if h!=1 and i!=h and w:
                assert j!=h
                add_unit(out[Q[h]],E[i,j],-tau*w/123)
    if extra:
        l,bundle,pure_extra=extra
        amp=add_label('extra',pure_extra)
        for k,r in pure_extra.items():add_unit(out[X[1]],k,-r)
        out[X[1]]['extra']=amp
        out[Q[l]]['extra']=amp/4
        for k,r in combine([(tau,bundle),(F(1,4),pure_extra)]).items():add_unit(out[Q[l]],k,-r)
    assert len(label)==171+3+6+int(bool(extra))
    for a,t in out.items():
        out[a]=clean(t)
        assert min(out[a].values())>0
        assert combine((v,label[k]) for k,v in out[a].items())==law[a], (point,a,combine([(-1,law[a])]+[(v,label[k]) for k,v in out[a].items()]))
    return out
def changing(routes):
    return {a for a in routes[0] if any(r[a]!=routes[0][a] for r in routes)}
def mixed(hist):
    C0={h for h,z in hist}
    J=C0-{1}
    vals=[data(h,units[z]) for h,z in hist]
    floor={e:min(v[e] for v in vals) for e in E}
    bad={i for (h,z),v in zip(hist,vals) for i in I if h!=1 and i!=h and v[i,h]>floor[i,h]}
    if 1 in C0:bad.add(1)
    dx={j for v in vals for i,j in E if v[i,j]!=floor[i,j]}
    for j0 in J:
        routes=[]
        for (h,z),v in zip(hist,vals):
            mid={i:('m',i) for i in I[1:]}
            if h!=1:mid[1]=('v',j0)
            for i in I[1:]:
                if i==h:continue
                mid['z',i]=('v',h if i==j0 and h!=1 else i)
            w={(i,j):v[i,j]-floor[i,j] for i,j in E if i not in bad}
            routes.append(packed((h,units[z]),v,w,mid))
        assert changing(routes)=={Q[i] for i in J}|{M[i] for i in bad}|{X[i] for i in dx}
for a,b in itertools.combinations(pts,2):
    if a[0]!=b[0]:mixed([a,b])
for n in [2,3,4]:
    for cs in itertools.combinations(I,n):
        mixed([p for p in pts if p[0] in cs])
print('PASS: all 96 mixed vertex pairs and 11 mixed full-corner families, every permitted j0')
for order,q0,q1,factor in [((3,4,2,1),units[4],units[3],2),((3,2,1,4),units[1],segment(units[2],units[3],F(1,2)),3)]:
    h,l,a,t=order
    x0=data(h,q0)
    x1=data(h,q1)
    W=x1[l,a]-x0[l,a]
    D0=x1[l,a]-x0[l,a]-x1[a,t]
    routes=[]
    for s0 in [F(0),F(1,factor),F(1)]:
        q=segment(q0,q1,s0)
        v=data(h,q)
        y=v[l,a]-x0[l,a]
        swap=y>v[a,t]
        u0=D0 if swap else 0
        w={(l,a):y,(l,t):W-y,(a,l):W-y+D0,(a,t):y-u0,(t,l):y,(t,a):W-y+u0}
        w.update({(h,i):v[h,i] for i in I if h!=i})
        mid={i:('m',i) for i in I}
        if swap:mid[a],mid[t]=mid[t],mid[a]
        mid.update({('z',i):('z',i) for i in I[1:] if i!=h})
        routes.append(packed((h,q),v,w,mid))
    assert changing(routes)=={X[i] for i in I}|{M[a],M[t]}
print('PASS: exact 190-label branch recomposition for exceptional endpoints plus the touching boundary, six varying routes')
routes=[]
for q in (units[2],units[3]):
    v=data(1,q)
    w={(1,i):v[1,i] for i in (2,3)}
    bundle=clean({E[1,i]:v[1,i]/123 for i in (2,3)})
    extra=clean({E[1,i]:v[i,1]/138 for i in (2,3)})
    mid={i:('m',i) for i in I[1:]}
    mid.update({('z',i):('z',i) for i in I[1:]})
    w.update({(i,j):v[i,j] for i,j in E if i!=1})
    routes.append(packed((1,q),v,w,mid,(4,bundle,extra)))
assert changing(routes)=={X[2],X[3]}
print('PASS: h=1, k=2, d=3, extra label on q2--q3. Only X2 and X3 vary at 191')
