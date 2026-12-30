"""Two-thirds selector. Operates on unscaled masses. No external dependencies."""
from itertools import permutations,combinations
from fractions import Fraction as Q
I=(1,2,3,4)
E=tuple(combinations(I,2))
A=tuple(permutations(I,2))
def pair(i,j):return (i,j)if i<j else(j,i)
def other(i,j):return tuple(t for t in I if t not in (i,j))
def stars(p):
    return {(i,c,j):p[j-1]+int(j==c)*p[i-1] if i!=c else Q() for i,j in A for c in I}
def tight(z):
    low={(i,j):max(z[i,c,j]+z[j,c,i]for c in I)for i,j in E}
    gap={(i,j):max(sum(z[v,w,t]for t in other(i,j))for v,w in ((i,j),(j,i)))for i,j in E}
    return low,gap
def capbound(low,gap,f):
    g=other(*f)
    return min((1-low[e]-2*gap[e]+low[r])/2 for e,r in ((f,g),(g,f)))
def sym(p,z,midpoint):
    """For sum_i inf p_i <= 1/4; no level-one rows. Returns physical x,y."""
    L,H=tight(z)
    assert all(L[f]+H[f]<=Q(1,2)for f in E)
    P={(i,j):p[i-1]+p[j-1] for i,j in E}
    b={}
    for f in E:
        if f[0]!=1:continue
        r=f,other(*f)
        cap=capbound(L,H,f)
        assert cap>=Q(1,8)
        l=max(L[e]-P[e]for e in r)
        u=min(1-H[e]-P[e]for e in r)
        assert l<=min(u,cap)
        b[f]=l,min(u,cap)
    assert sum(v[0]for v in b.values())<=0<=sum(v[1]for v in b.values())
    s={f:Q()for f in b}
    for order in permutations(b):
        spare=-sum(v[0]for v in b.values())
        for f in order:
            l,u=b[f]
            add=min(spare,u-l)
            spare-=add
            s[f]+=(l+add)/6
        assert spare==0
    assert sum(s.values())==0 and all(l<=s[f]<=u for f,(l,u)in b.items())
    x={f:P[f]+s[f if 1 in f else other(*f)] for f in E}
    assert all(L[f]<=x[f]<=1-H[f]for f in E)
    return x,midpoint(p,x,z)
from collections import Counter
if not __debug__:raise SystemExit("enable assertions")

def midpoint(p,x,z):
    # Parameterize the forward coordinates by w = y_ab and the two linear
    # row identities, then intersect six half lines. All masses unscaled.
    def edge(i,j):return x[min(i,j),max(i,j)]
    y={(c,c,j):Q() for c,j in permutations(I,2)}
    for c in I:
        a,b,d=sorted(set(I)-{c})
        tri=((a,b),(b,d),(d,a))
        for i,j in tri:y[i,c,c]=edge(i,c)
        # y_bd = 1 - x_bc - x_ab + w; y_da = x_da - (1 - x_ac - w)
        off=(0,1-edge(b,c)-edge(a,b),edge(d,a)+edge(a,c)-1)
        band=[(z[i,c,j]-v,edge(i,j)-z[j,c,i]-v) for (i,j),v in zip(tri,off)]
        l=max(q[0] for q in band);u=min(q[1] for q in band)
        assert l<=u
        for (i,j),v in zip(tri,off):
            y[i,c,j]=(l+u)/2+v
            y[j,c,i]=edge(i,j)-y[i,c,j]
    assert all(v>=z[q] for q,v in y.items())
    return y
def centers(p,y,fixed):
    """Return original mean and proposed replacement for preparation only."""
    arcs=tuple(permutations(I,2))
    old={(i,j):sum(y[i,c,j] for c in I)/4 for i,j in arcs}
    assert len(fixed)==1
    if fixed:
        h,=fixed
        R=set(I)-{h}
        now=old.copy()
        for i,j in permutations(R,2):
            now[i,j]=sum(y[i,c,j] for c in R)/3
        v={i:Q(3,4)-sum(now[i,j] for j in I if i!=j)for i in R}
        assert sum(v.values())==0 and min(v.values())>=-Q(1,6) and max(v.values())<=Q(1,12)
        for i,j in permutations(R,2):
            now[i,j]+=(v[i]-v[j])/3
    assert max(now.values())<=Q(3,4)
    for i,j in arcs:
        assert now[i,j]+now[j,i]==y[i,j,j]
        assert sum(now[i,k]for k in I if k!=i)==Q(3,4)
    return old,now
def rebalance(labs,p,y,fixed,H,perm,model):
    """After make() has brought rows back into original coordinates.
    Keys for labels (incl. H) still use the numbering after permutation.
    """
    old,now=centers(p,y,fixed)
    labs=labs.copy()
    for i in I:
        a=perm[i]; k=model['k'](a)
        delta={(-2,model['V'](i,j)):2*(old[i,j]-now[i,j]) for j in I if j!=i}
        assert not sum(delta.values())
        patch={k:-Q(1,24),k+4:Q(2,9) if a in H else Q(1,5)}
        if a not in H:patch[k+3]=Q(1,45)
        for index,factor in patch.items():
            r=Counter(labs[index])
            for w,t in delta.items(): r[w]+=factor*t
            assert min(r.values())>=0
            labs[index]=+r
    return labs

def choose(P,doc,env):
    """Use a valid minimal certificate; return chosen z, orientations and
    constants() argument. Only constants() uses the returned modified data.
    The original price certificate remains valid and is not changed.
    """
    data=doc['p']
    G,F=[env['parse_name'](data[k])for k in ('group','fixed')]
    marks=env['summary'](P)
    keys=env['system'](*marks,G,F)[0]
    lo,hi,zz=env['unroll'](G,keys,map(Q,data['solution']),F)
    z={k:t/4 for k,t in zz.items()}
    mid=midpoint
    if F:
        rows=[]
        for p in P:
            x,_=env['orient'](p,lo,hi,zz)
            rows.append((x,mid(p,x,z)))
        return z,rows,doc
    a=tuple(min(p[i]for p in P)for i in range(4))
    if sum(a)>=Q(1,4):
        assert G==I
        z={k:t/(4*sum(a))for k,t in stars(a).items()}
        rows=[({(i,j):p[i-1]+p[j-1]for i,j in E},stars(p))for p in P]
        # Also produce a fully validated certificate for this choice of z.
        L,H=tight(z)
        def scaled(k):
            if k[0]=='z':return str(4*z[k[1:]])
            return str(4*(L if k[0]=='L'else H)[k[1:]])
        doc={**doc,'p':{**data,'solution':[scaled(k)for k in keys]}}
        env['certify'](P,doc['p'])
        return z,rows,doc
    return z,[sym(p,z,mid)for p in P],doc
