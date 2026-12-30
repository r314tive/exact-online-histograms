"""Finite premises for arbitrary subsets of the affine191 family.
Run with nice -n 15 python3 -IBS verify_subsets.py. Exact, local, no solver.
"""
from pathlib import Path
import runpy, json
from itertools import product, permutations, combinations
here=Path(__file__).resolve().parent
old=runpy.run_path(str(here.parent/'check.py'))
globals().update({k:v for k,v in old.items() if not k.startswith('_')})
doc=load('critique30/affine191.json')
axes={(a,b,c,d):list(map(F,v)) for a,b,c,d,*v in load('critique30/affine191-axes.json')}
pts={(h,j):get(doc,axes,h,j) for h,j in product(I,repeat=2)}
m0,r0,tau=F(4,123),F(2,69),F(41,184)
assert tau*m0==r0/4
m=lambda B,i,j:123*B[M[i]].get(E[i][j],0)
def proj(B):return {k:x for k,x in B.items() if k[0]>=0}
def scale(z,r):return {k:r*x for k,x in z.items() if r*x}
def dummy(i,h):
    assert i in I[1:] and h!=i
    return {(c,U[1] if c==i else E[i][h][1]):F(1) for c in C}
def residual(B,i,h):
    z=add(B[Q[i]].copy(),proj(B[R[i]]),-F(3,4))
    if i!=h:return add(z,dummy(i,h),-r0/4)
    for j in I:
        if j!=h:add(z,proj(B[M[j]]),-tau)
    return z
def match_basis(z,L):
    # Unit pure, skip u, or one of four deterministic off-diagonal rows.
    w=z.copy()
    t={}
    for k in list(w):
        if k[0]<0:
            l,=[l for l in range(171) if L[l]=={k:1}]
            t[l]=w.pop(k)
    for j in I:
        if (0,U[j]) not in w:continue
        f=lambda c:(1 if c==0 else 0) if j==1 else (1 if c==j else j)
        y={(c,U[f(c)]):F(1) for c in C}
        l,=[l for l in range(171) if L[l]==y]
        t[l]=w[0,U[j]]
        add(w,y,-t[l])
    assert not w and all(x>0 for x in t.values())
    return t
def proof_mats():
    b=pts[1,1][2]
    base_pure={k:w for k,w in b.items() if pure(w) and k not in X.values()}
    assert len(base_pure)==922 and rank(base_pure.values())==160
    paths=here/'robust11.json'
    print('robust11.json',sha256(paths.read_bytes()).hexdigest())
    cert=json.loads(paths.read_bytes())
    assert len(cert)==len(units)==14 and {(c,v) for c,v,_ in cert}==units
    for c,v,rows in cert:
        assert len(rows)==11
        used=set()
        for row in rows:
            z={}
            for s,k,t in row:
                assert (s,k) not in used and F(t)
                used.add((s,k))
                add(z,base_pure[s,k],F(t))
            assert z=={(c,v):1}
    print('PASS 14 unit vectors, each with 11 pairwise disjoint exact expressions')
    special=set(M.values())|{(K[i]-1,0) for i in I}|{(K[i],a) for i,a in product(I,C)}
    off={k:{p:x for p,x in t.items() if p[0]>=0 or p==(-1,abc)} for k,t in b.items()
         if k not in special and not pure(t) and not any((c,U[c]) in t for c in C)}
    assert len(off)==87 and rank(off.values())==6
    assert all(B[k]==b[k] for k in set(off)|set(base_pure) for T,L,B in pts.values())
    for i in range(3):
        n={}
        sel=[]
        for k,r in off.items():
            t=len(n)
            elim(r,n)
            if len(n)>t:sel.append(k)
        assert len(sel)==6
        print('PASS ordinary disjoint projected basis',i+1,sel)
        for k in sel:del off[k]
def arrays():
    fixed={}
    for (h,j),(T,L,B) in pts.items():
        assert all(not edges & B[k].keys() for k in ordinary)
        for i in I:
            v=B[M[i]]
            assert {k for k in v if k[0]<0}=={S[i]}|{E[i][t] for t in E[i] if m(B,i,t)>0}
            assert v[S[i]]==F(18,123) and mass(proj(v))==F(4+8*int(h==i),123)
            assert all(k in units or k==(-1,abc) for k in B[Q[i]] if k[0]<0)
            assert edges&B[R[i]].keys()<=set(E[i].values())
            assert not (B[Q[i]].keys()&set(E[i].values()))
            assert all(B[Q[i]][e]==F(2,23) for e in edges-set(E[i].values()))
            assert sum(m(B,i,t) for t in E[i])==26-8*int(h==i)
            for t,e in E[i].items():
                assert m(B,i,t)==138*B[X[t]].get(e,0)
                assert m(B,i,t)+m(B,t,i)==18-4*int(h in (i,t))
                assert 0<=m(B,i,t)<=18
            if i==1:continue
            u=residual(B,i,h)
            key=(i,i==h)
            assert fixed.setdefault(key,u)==u
            match_basis(u,L)
        if h==1:
            w={}
            for i in I[1:]:add(w,dummy(i,1),m0)
            assert w==proj(B[M[1]])
        if h==3:
            assert S[1] not in B[Q[3]] and S[2] not in B[Q[3]]
    assert len(fixed)==6
    print('PASS all vertices. m_ij=138u_ji, pair/row sums, exact M, Q, R and B supports')
    print('PASS dummy Q decompositions for all off-center i,h, fixed center and leaf residuals, M1 sum')
def slice_bounds():
    # r(q)=m_lh(q) is held fixed. Maximize m_la(q)-m_la(q')-m_ab(q)
    # over pairs with r(q)=r(q'). At an extreme pair at most three
    # entries of (q,q') are positive, so their level is a vertex value.
    special={(3,2,1,4),(3,4,2,1)}
    positive=set()
    for h,l,a,b in permutations(I):
        if h==1:continue
        vectors=[pts[h,j][2] for j in I]
        r=[m(t,l,h) for t in vectors]
        x=[m(t,l,a) for t in vectors]
        c=[m(t,a,b) for t in vectors]
        def vals(obj,t):
            z=[obj[i] for i in range(4) if r[i]==t]
            for i,j in product(range(4),repeat=2):
                if r[i]<t<r[j]:
                    z.append(obj[i]+(obj[j]-obj[i])*(t-r[i])/(r[j]-r[i]))
            return z
        bound=max(max(vals([u-v for u,v in zip(x,c)],t))-min(vals(x,t)) for t in set(r))
        if bound>0:
            positive.add((h,l,a,b))
            assert bound==2 and max(x)<=10
        if (h,l,b,a) in special:assert bound<=-8
        print('ordered slice',h,l,a,b,'max defect',bound)
    assert positive==special
    print('PASS only two positive ordered defects. Bound 2. Reverse defects at most -8')
def count_cases():
    # Tight exceptional counts, including the number of labels usable on Q_i.
    for h in I:
        adj={i:set(I)-{h} if i==h else {h} for i in I}
        for bits in product((0,1),repeat=3):
            D={i for i,t in zip(I[1:],bits) if t}
            n={i:len(D&v)+bool(v-D) for i,v in adj.items()}
            if sum(n.values())+16-len(D)!=19:continue
            assert h in D or h==1 and D==set(I[1:])
            assert all(n[i]==1 for i in I if i!=h)
            for i in I[1:]:
                if i==h:assert i in D and len(adj[i])==3
                if i!=h and i not in D:assert {1,i}<=adj[h]-D
    print('PASS equality patterns and two distinct unsplit neighbors for unshared non-1 leaf')
if __name__=='__main__':
    print(sys.version,platform.system(),platform.release(),platform.machine())
    proof_mats()
    arrays()
    slice_bounds()
    count_cases()
