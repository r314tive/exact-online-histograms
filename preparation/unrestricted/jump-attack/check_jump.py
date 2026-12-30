"""Independent check of the oscillation bound. From jump-attack run nice -n 15 python3 -IBS check_jump.py.
Only the two original machine arrays and a seven-expression certificate are numerical inputs.
"""
from pathlib import Path
import json, hashlib, platform, sys
from itertools import product, permutations, combinations, combinations_with_replacement
from fractions import Fraction as F
from collections import defaultdict
root=Path(__file__).resolve().parents[1]
assert __debug__
print(sys.version, platform.system(), platform.release(), platform.machine())
for f in ('width.tex','addenda/switching.tex',
          'critique30/affine191.json','critique30/affine191-axes.json','robust-routes.json'):
    print(hashlib.sha256((root/f).read_bytes()).hexdigest(),f)
_,trans,resp=json.loads((root/'critique30/affine191.json').read_bytes())['layers']
axes=json.loads((root/'critique30/affine191-axes.json').read_bytes())
I=(1,2,3,4)
C=(0,*I)
s=dict(zip(I,(44,33,26,20)))
M={i:(s[i],-1) for i in I}
X={i:(s[i]+1,-1) for i in I}
Q={i:(s[i]+1,i) for i in I}
R={i:(s[i]+1,i%4+1) for i in I}
Y=[''.join(t) for t in combinations_with_replacement('01234',5)]
U={i:'01234'.replace(str(i),'') for i in C}
S={i:(-1,'0'+U[i]) for i in I}
skip_u=(-1,'01234')
def V(i,j):
    return '00'+''.join(str(k) for k in I if k not in (i,j))
def E(i,j):return (-2,V(i,j))
edges={E(i,j) for i,j in combinations(I,2)}
units=edges|set(S.values())|{(-2,U[i]) for i in I}
def add(*terms):
    out=defaultdict(F)
    for k,row in terms:
        for i,v in row.items():out[i]+=k*v
    return {i:v for i,v in out.items() if v}
def wt(z):
    a={sum(v for (c,w),v in z.items() if c<0 or c==d) for d in C}
    assert len(a)==1 and min(z.values(),default=1)>0
    return a.pop()
def fr(z):
    return {k:x for k,x in z.items() if k[0]>=0}
def pure(z):return not fr(z) and skip_u not in z
def decode(raw):
    # A branch is collapsed after composing all the outputs, independently
    # of the classification of the encoder's individual labels.
    row={}
    for (c,n),v in raw.items():
        w=Y[n]
        if c>=0:
            assert str(c) in w
            w=w.replace(str(c),'',1)
        row[c,w]=v
    for w in {w for (c,w) in row if c==0}:
        b=min(row.get((c,w),0) for c in C)
        if b:
            row[-2,w]=b
            for c in C:row[c,w]-=b
    return {i:v for i,v in row.items() if v}
base={}
for kind,layer in enumerate([trans,resp]):
    prefix='' if kind else 'next_'
    for i,r in enumerate(layer):
        for c,row in enumerate([r[prefix+'skip'],*r[prefix+'read']],-1):
            for n,v in row.items():base[kind,i,c,int(n)]=F(v)
change={(kind,i,c,n):tuple(map(F,a)) for kind,i,c,n,*a in axes}
assert change.keys()<=base.keys() and len(change)==len(axes)
assert all((i,c) in X.values() and n<171 if not kind else i>=171 for kind,i,c,n in change)
def machine(h,j):
    T=defaultdict(dict)
    raw=defaultdict(dict)
    for key,v in base.items():
        a,i,c,n=key
        if key in change:
            d=change[key]
            v+=d[h-1]+d[3+j]
        assert v>=0
        if v:
            if a:raw[i][c,n]=v
            else:T[i,c][n]=v
    L={n:decode(v) for n,v in raw.items()}
    assert len(L)==191 and all(wt(row)==1 for row in L.values())
    B={a:decode(add(*((x,raw[n]) for n,x in t.items()))) for a,t in T.items()}
    assert len(B)==1049 and all(wt(B[a])==sum(t.values()) and
        B[a]==add(*((x,L[n]) for n,x in t.items())) for a,t in T.items())
    return dict(T),L,B
def rank(rows):
    piv={}
    for row in rows:
        rem=row
        while rem:
            c=min(rem)
            if c in piv:rem=add((1,rem),(-rem[c],piv[c]))
            else:
                piv[c]=add((1/rem[c],rem))
                break
    return len(piv)
pts={(h,j):machine(h,j) for h in I[1:] for j in I}
tau=F(41,184)
g=F(2,69)
f=F(4,123)
assert tau*f==g/4
def m(B,i,j):return 123*B[M[i]].get(E(i,j),0)
def get(B,k):return B.get(k,0)

def premises():
    baseline=pts[2,1][2]
    fixed={k:v for k,v in baseline.items() if pure(v) and k not in X.values()}
    assert len(fixed)==922 and rank(fixed.values())==160
    cert=json.loads((root/'robust-routes.json').read_bytes())
    assert len(cert)==14 and {(i,v) for i,v,_ in cert}==units
    for i,v,rows in cert:
        assert len(rows)==7
        seen=set()
        for row in rows:
            assert all((s,c) not in seen for s,c,x in row)
            seen.update((s,c) for s,c,x in row)
            assert add(*((F(x),fixed[s,c]) for s,c,x in row))=={(i,v):1}
    print('PASS 922 fixed pure branches, rank 160. 14 unit vectors x 7 disjoint expressions.')
    for h in I[1:]:
        adj={v:({h} if v!=h else set(I)-{h}) for v in I}
        patterns=[]
        for mask in product([False,True],repeat=3):
            D={i for i,b in zip(I[1:],mask) if b}
            n={v:len(nbr&D)+int(bool(nbr-D)) for v,nbr in adj.items()}
            count=16-len(D)+sum(n.values())
            assert count>=19
            if count==19:
                assert h in D and all(n[i]==1 for i in adj[h])
                patterns.append(sorted(D))
        assert len(patterns)==4
        print('PASS graph h',h,'tight D',patterns)
        refT,refL,ref=pts[h,1]
        special=set(M.values())|{(s[i],0) for i in I}|{(s[i]+1,c) for i in I for c in C}
        ten=[(75,i) for i in I]+[(132+2*i,-1) for i in I]+[(22,4),(75,-1)]
        four=[(s[i],i) for i in I]
        def proj(z):return {k:x for k,x in z.items() if k[0]>=0 or k==skip_u}
        for j in I:
            T,L,B=pts[h,j]
            assert all(B[k]==fixed[k] for k in fixed)
            assert all(B[k]==ref[k] for k in B if k not in list(M.values())+list(X.values()) and k[1]!=0)
            assert all(T[k]==refT[k] for k in T if k not in X.values())
            # Full labels other than the M,N,P rows are constant at fixed h.
            assert all(v==refL[k] for k,v in L.items() if k not in {171+5*i+j for i in range(4) for j in range(3)})
            assert all(not edges.intersection(B[k]) for k in ten+four)
            assert rank(proj(B[k]) for k in ten)==6
            assert all(B[k]==ref[k] for k in ten+four)
            assert all(not B[k].get((c,U[c])) for k in ten+four for c in C)
            assert all(set(w for (c,w) in B[k] if c>=0)<=set(U.values()) for k in ten+four)
            assert all((0,U[0]) in B[k] and (0,U[0]) not in B[Q[h]] for k in
                [(v,i) for i,v in zip(I,(119,129,132,141))])
            assert rank({k:x for k,x in B[v,i].items() if k[0]>=0 and k[1]==U[k[0]]}
                        for i,v in zip(I,(119,129,132,141)))==4
            assert all(skip_u not in B[R[i]] and B[R[i]].get((0,U[i]),0)==g*(i==1) for i in I)
            assert wt(fr(B[R[h]]))==g and B[R[h]][h,U[h]]==g
            assert B[Q[h]][h,U[h]]==3*g/4
            assert not ({E(h,i) for i in I if i!=h}&B[Q[h]].keys())
            assert not (B[R[h]].keys()&edges&B[Q[h]].keys())
            if h==3:assert {i for i in I if S[i] in B[Q[3]]}=={3,4}
            for i in I:
                z=B[M[i]]
                assert wt(z)==F(48,123) and z[S[i]]==F(18,123)
                assert wt(fr(z))==(1+2*int(i==h))*f and fr(z)==fr(ref[M[i]])
                assert {k for k in z if k[0]<0}<={S[i]}|{E(i,t) for t in I if t!=i}
                assert sum(m(B,i,t) for t in I if t!=i)==26-8*int(i==h)
                assert B[X[i]].keys()<=units and wt(B[X[i]])==F(8,23)
                if i!=h:
                    assert z[i,V(i,h)]==f and B[Q[h]][i,V(h,i)]==B[R[h]][i,V(h,i)]==g
                    assert all((i,V(h,i)) not in B[M[t]] for t in I if t!=i)
                    assert all((h,V(h,i)) not in B[Q[h]] for i in adj[h])
                for t in I:
                    if i==t:continue
                    assert m(B,i,t)==138*get(B[X[t]],E(t,i))
                    assert m(B,i,t)+m(B,t,i)==18-4*int(h in (i,t))
                    if h not in (i,t):assert B[Q[h]][E(i,t)]==F(2,23)
        for pos in ref:
            support=set().union(*(pts[h,j][2][pos] for j in I))
            for w in {w for (c,w) in support if c==0}:
                assert any((c,w) not in support for c in I)
    print('PASS 12 corners. M,X,Q,R identities, branch supports, common zero, fixed responses outside M,N,P.')
premises()

def ordinary_check():
    # Fixed-array version of Lemma off. Since rho=e1 the only needed
    # positive y_ci entries are y_21,y_31,y_41.
    for h in I[1:]:
        B=pts[h,1][2]
        def p(row):return {k:56*x for k,x in row.items() if k[0]>=0 or k==skip_u}
        one={(c,U[j]):F(1) for c in C for j in C if c!=j}
        v=[]
        for i in I:
            e,d,b=map(p,[B[75,i],B[132+2*i,-1],B[s[i],i]])
            assert all(skip_u not in row and all((c,U[i]) not in row for c in C) for row in (e,d))
            assert wt(e)==2 and wt(d)==F(4,3)
            c_i=add((F(3,4),e),(F(9,8),d))
            w_i=add((1,one),(-1,c_i))
            for c in C:
                if c!=i:assert w_i[c,U[i]]==1 and sum(k[0]==c for k in w_i)==1
            if i!=1:assert get(w_i,(i,U[1]))>0
            v.append(add((1,e),(F(41,112),b)))
        assert all(z==v[0] for z in v)
        assert v[0][skip_u]==F(9,2) and wt(fr(v[0]))==4
        assert all(v[0][0,U[i]]==F(5,6)+F(2,3)*(i==1) for i in I)
    print('PASS ordinary seven-label argument, rank-six rows, forced column 1, common V.')
ordinary_check()
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def vec(h,i,j):return tuple(m(pts[h,n][2],i,j) for n in I)
vertices=[tuple(F(i==j) for i in I) for j in I]
def pair_extremes(r):
    # Three equations, two probability constraints and equal levels.
    for j in range(4):
        for k in range(4):
            if r[j]==r[k]:yield vertices[j],vertices[k]
        for k,v in combinations(range(4),2):
            if r[k]==r[v]:continue
            u=(r[j]-r[v])/(r[k]-r[v])
            if 0<u<1:
                b=tuple(u*x+(1-u)*y for x,y in zip(vertices[k],vertices[v]))
                yield vertices[j],b
                yield b,vertices[j]
def defect():
    special={(3,2,1,4),(3,4,2,1)}
    positive=set()
    for h,l,a,t in permutations(I):
        if h==1:continue
        r,x,c=vec(h,l,h),vec(h,l,a),vec(h,a,t)
        ext=list(pair_extremes(r))
        val=max(dot(x,q)-dot(c,q)-dot(x,v) for q,v in ext)
        if val>0:
            positive.add((h,l,a,t))
            assert val==2 and max(x)<=10
        if (h,l,t,a) in special:assert val<=-8
        print('order',h,l,a,t,'extreme pairs',len(ext),'max defect',val,
              'level',*r,'x',*x,'m_at',*c)
    assert positive==special
    print('PASS ordered slice upper bounds.')
defect()

def interpolate(q,h):
    assert min(q)>=0 and sum(q)==1
    data=[]
    for d in range(3):
        rows=[pts[h,i][d] for i in I]
        new={}
        for k,r in rows[0].items():
            if all(tab[k]==r for tab in rows):new[k]=r
            else:new[k]=add(*((v,tab[k]) for v,tab in zip(q,rows)))
        data.append(new)
    return data
def make(q,order,alpha,W,D,B,z):
    h,l,a,t=order
    T,L,rows=interpolate(q,h)
    y=m(rows,l,a)-alpha
    pack={l:{a:y,t:W-y}, a:{l:B-y,t:y-z}, t:{l:y,a:B-D-y+z},
          h:{k:m(rows,h,k) for k in (l,a,t)}}
    # Keep every full Q_i except Q_h. Replace the four M labels in place.
    gone,=T[Q[h]]
    del L[gone]
    indices={i:next(iter(T[M[i]])) for i in I}
    assert len(set(indices.values()))==4
    if z:indices[a],indices[t]=indices[t],indices[a]
    unit={next(iter(v)):i for i,v in L.items() if len(v)==1 and i<=160}
    T[Q[h]]={}
    for i in I:
        v=fr(rows[M[i]])
        for j,x in pack[i].items():
            assert 0<=x<=m(rows,i,j)
            if x:v[E(i,j)]=x/123
        mass=wt(v)
        r=indices[i]
        L[r]=add((1/mass,v))
        remain=add((1,rows[M[i]]),(-1,v))
        T[M[i]]={r:mass,**{unit[k]:v for k,v in remain.items()}}
        if i!=h:T[Q[h]][r]=tau*mass
        if i in (a,t):
            assert mass*123==4+B-(z if i==a else D-z)
            assert indices[t if i==a else a] not in T[M[i]]
    # In the original numbering label 167 returns U_1 at zero and U_0 elsewhere.
    # Label 170 for centers 2,3 (169 for center 4) serves the other residue.
    T[Q[h]].update({175+5*(h-1):3*g/4,167:F(5,138),169 if h==4 else 170:g})
    other=add((1,rows[Q[h]]),*((-v,L[i]) for i,v in T[Q[h]].items()))
    T[Q[h]].update({unit[k]:v for k,v in other.items()})
    assert len(L)==190 and sum(map(pure,L.values()))==160 and len(T)==1049
    assert all(wt(r)==1 for r in L.values()) and all(min(r.values())>0 for r in T.values())
    assert set().union(*T.values())==L.keys()
    for k,r in T.items():
        assert add(*((x,L[n]) for n,x in r.items()))==rows[k]
    return T,L
def tv(r,s):
    tot=sum(r.values())
    assert tot==sum(s.values())>0
    return sum(abs(x) for x in add((1,r),(-1,s)).values())/(2*tot)
def blend(p,q,t=F(1,2)):return tuple((1-t)*a+t*b for a,b in zip(p,q))
def inspect(name,order,points,expect):
    h,l,a,t=order
    level,x,c=vec(h,l,h),vec(h,l,a),vec(h,a,t)
    assert len({dot(q,level) for q in points})==1
    assert {i for i in I if i!=h and len({dot(q,vec(h,i,h)) for q in points})>1}=={a,t}
    pairs=[(dot(q,x),dot(q,c)) for q in points]
    alpha=min(v for v,b in pairs)
    W=max(v for v,b in pairs)-alpha
    D=max(F(0),max(v-b for v,b in pairs)-alpha)
    assert (W,D)==expect
    assert all(v-alpha>=D or v-alpha<=b for v,b in pairs)
    print(name,'m_lh',dot(points[0],level),'pairs',[(str(v),str(b)) for v,b in pairs],
          'W',W,'D',D,flush=True)
    mid=points[len(points)//2]
    if D:
        assert dot(mid,x)-alpha==D==dot(mid,c)
        assert pairs[0][0]==alpha and pairs[-1][0]>alpha+D
        assert pairs[0][0]-alpha<=pairs[0][1] and pairs[-1][0]-alpha>pairs[-1][1]
    d={i for i in I if any(len({dot(q,vec(h,j,i)) for q in points})>1 for j in I if j!=i)}
    costs=[]
    for B in sorted({W+D,max(W,2*D)}):
        tabs=[make(q,order,alpha,W,D,B,D if dot(q,x)-alpha>=D else F(0)) for q in points]
        changed={k for k in tabs[0][0] if any(T[k]!=tabs[0][0][k] for T,L in tabs)}
        assert changed=={X[i] for i in d}|{M[a],M[t]}
        if D:
            T0,L0=make(mid,order,alpha,W,D,B,F(0))
            T1,L1=make(mid,order,alpha,W,D,B,D)
            assert {k for k in T0 if T0[k]!=T1[k]}=={M[a],M[t]}
            assert {i for i in L0 if L0[i]!=L1[i]}=={171+(j-1)*5 for j in [a,t]}
            for i in (a,t):
                r,q=T0[M[i]],T1[M[i]]
                diff=add((123,r),(-123,q))
                assert sorted(map(abs,diff.values()))==[D,4+B-D,4+B]
                assert tv(r,q)==(4+B)/48
            costs.append(str(tv(T0[M[a]],T1[M[a]])))
            for q,z,T2,L2,T3,L3 in [(points[0],0,tabs[0][0],tabs[0][1],T0,L0),
                                    (points[-1],D,tabs[-1][0],tabs[-1][1],T1,L1)]:
                t0,l0=make(blend(q,mid),order,alpha,W,D,B,z)
                for obj,r,s in [(t0,T2,T3),(l0,L2,L3)]:
                    assert all(v==add((F(1,2),r[k]),(F(1,2),s[k])) for k,v in obj.items() if r[k]!=s[k])
                    assert all(v==r[k] for k,v in obj.items() if r[k]==s[k])
    print('PASS 190 labels, all 1049 rows, d',len(d),'TV for min B and W+D',costs,flush=True)
def cases():
    o1,o2=(3,2,1,4),(3,4,2,1)
    seg=lambda u:(F(0),F(0),u,1-u)
    inspect('JUMP 1',o2,[seg(u) for u in (F(1,4),F(1,2),F(1))],(3,1))
    inspect('JUMP 2',o1,[(F(1,2),0,0,F(1,2)),(F(1,2),F(1,16),F(3,16),F(1,4)),
                         (0,F(1,6),0,F(5,6))],(F(5,3),1))
    inspect('sharp extra',o1,[(F(2,3),0,0,F(1,3)),(F(2,3),F(1,12),F(1,4),0),
                              (0,F(2,9),0,F(7,9))],(F(20,9),F(4,3)))
    inspect('one-piece D=0',o2,[seg(F(1,4)),seg(F(1,2))],(1,0))
    r,x,c=vec(3,2,3),vec(3,2,1),vec(3,1,4)
    for i,q in enumerate(vertices):
        assert r[i]==8-x[i]+F(3,2)*c[i]+2*q[3]==10-x[i]+c[i]-2*q[0]
        assert c[i]>=F(2,5)*x[i]
    r,x,c=vec(3,4,3),vec(3,4,2),vec(3,2,1)
    for i,q in enumerate(vertices):
        assert r[i]==6+2*q[0]
        assert x[i]==2*(1-q[0])+4*(q[1]+q[2])
        assert c[i]==2*(q[1]+q[2])+8*q[1]
    print('PASS sharp extra above (4+W)/48 at equality:',(2*F(4,3)-F(20,9))/48)
cases()

def exclusive():
    Tset={'000'+str(d) for d in I}
    for (h,j),(_,L,B) in pts.items():
        def sup(k,c):return {v for a,v in B[k] if a==c}
        for i in I:
            mi,ni,pi,qi,ri=M[i],(s[i],0),(s[i]+1,0),Q[i],R[i]
            assert sup(ni,i)==sup(ri,i)=={U[i]}
            assert any(sup(ni,c)&Tset for c in C)
            assert all(not sup(k,c)&Tset for k in (mi,qi,ri) for c in C)
            assert sup(pi,i) and sup(pi,i)<=Tset
            assert all(sup(pi,c)<={U[i]}|Tset for c in C)
            assert B[pi][i%4+1,U[i]]==g
            assert all(U[0] not in sup(k,0) for k in (ni,ri,qi))
            assert all(U[d] not in sup(k,d) for k in (ni,ri,qi) for d in I if d!=i)
            assert B[qi][i,U[i]]==3*g/4 and B[ri][i,U[i]]==g and wt(fr(B[ri]))==g
            assert U[i] not in sup(qi,0)
            assert sup(mi,i)<={V(i,t) for t in I if t!=i}
            for c in C:
                assert sup(mi,c)<={U[i]}|{V(i,t) for t in I if t!=i and t!=c}
                assert sup(qi,c)<=set(U.values())|{V(i,t) for t in I if t!=i}
            assert sup(qi,i)<=set(U.values())
            for t in I:
                if i==t:continue
                assert B[mi].get((i,V(i,t)),0)==f*int(h in (i,t))
                assert B[qi].get((t,V(i,t)),0)==B[ri].get((t,V(i,t)),0)==g*int(h in (i,t))
        for i,v in zip(I,(119,129,132,141)):
            assert sup((v,i),0)=={U[0]}
        for k,r in L.items():
            if k<171:assert r==pts[2,1][1][k]
    print('PASS exceptional F support and ordinary diagonal exclusions, 12 corners.')
exclusive()

def stress():
    # Finite stress on a rational grid. For the upper construction all inequalities
    # are checked directly. The continuity statements are proved in the report.
    grid=[(F(i,6),F(j,6),F(k,6),F(6-i-j-k,6))
          for i in range(7) for j in range(7-i) for k in range(7-i-j)]
    counts=defaultdict(int)
    for h,l,a,t in permutations(I):
        if h==1:continue
        if (h,l,a,t) in {(3,2,4,1),(3,4,1,2)}:continue  # prescribed orientation
        side=[(l,a),(l,t),(a,l),(a,t),(t,l),(t,a)]
        vals=[vec(h,i,j) for i,j in side]
        levels=defaultdict(list)
        for q in grid:
            v=tuple(dot(q,col) for col in vals)
            levels[dot(q,vec(h,l,h))].append(tuple(int(6*x) for x in v))
            assert all((6*x).denominator==1 for x in v)
        for group in levels.values():
            for n in (2,3):
                for fam in combinations(group,n):
                    if len({v[2]+v[3] for v in fam})==1:continue
                    alpha=min(v[0] for v in fam)
                    W=max(v[0] for v in fam)-alpha
                    D=max(0,max(v[0]-v[3] for v in fam)-alpha)
                    if any(v[3]<v[0]-alpha<D for v in fam):
                        counts['triple']+=1
                        continue
                    counts['W=0' if W==0 else 'D=0<W' if D==0 else '2D>W' if 2*D>W else '0<2D<=W']+=1
                    for B in {max(W,2*D),W+D}:
                        for v in fam:
                            y=v[0]-alpha
                            zz=[D if y>=D else 0]
                            if B==W+D and y<=v[3] and y>=D:zz.append(0)
                            for z in zz:
                                pack=(y,W-y,B-y,y-z,y,B-D-y+z)
                                assert all(0<=w<=m for w,m in zip(pack,v)),(h,l,a,t,alpha,W,D,B,z,fam,v,pack)
                                assert [pack[0]+pack[2],pack[1]+pack[4],pack[3]+pack[5]]==[B,W,B-D]
                                assert sorted([sum(pack[2:4]),sum(pack[4:])])==[B-D,B]
    print('PASS denominator-six grid. Ordered tests with k=2, including both choices on overlaps:',dict(counts))
stress()

def bad_order_control():
    # Deliberately violate the orientation rule on the endpoints of example 2.
    qs=[(0,F(1,6),0,F(5,6)),(F(1,2),0,0,F(1,2))]
    x=[dot(q,vec(3,2,4)) for q in qs]
    alpha=min(x)
    W=max(x)-alpha
    y=x[0]-alpha
    D=max(0,max(v-alpha-dot(q,vec(3,4,1)) for q,v in zip(qs,x)))
    cap=dot(qs[0],vec(3,1,4))
    assert D==0 and W-y==F(5,3)>cap==F(2,3)
    print('CONTROL reversed order (3,2,4,1), D=0: w_ta',W-y,'exceeds m_ta',cap)
bad_order_control()
print('ALL CHECKS PASSED')
