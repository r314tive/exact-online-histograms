"""Exact check of the pure-branch lower bound. Read REPORT.md for the real rank argument.

Run python3 -IBS verify.py. Uses only the original full face generator and dual
in H/constrained. In particular it never reads any affine or primal solution.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement as multisets
from math import gcd, lcm, comb, prod
from pathlib import Path
import runpy

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
H = Path(__file__).resolve().parents[2]
A = tuple(range(5))
I = frozenset(A[1:])
Y = list(multisets(A, 5))
V = list(multisets(A, 4))
U = [tuple(x for x in A if x != i) for i in A]
X = [v for v in V if len(set(v)) == 3]
assert len(X) == 30
K = {1:44, 2:33, 3:26, 4:20}
R = {1:153, 2:113, 3:110, 4:108}
M = {(1,2):65, (1,3):62, (1,4):60, (2,1):88, (2,3):71, (2,4):69,
     (3,1):92, (3,2):79, (3,4):73, (4,1):94, (4,2):81, (4,3):76}
N = {1:(133,170), 2:(135,174), 3:(137,176), 4:(139,177)}

def word(*xs):
    return tuple(sorted(xs))

def n(i,j):
    return word(i,i,*(I-{i,j}))

def a(i,x):
    return word(0,i,i,x)

def d(x,y):
    return word(0,0,x,y)

def linear(*terms):
    out = Counter()
    for c,r in terms:
        for j,v in r.items():
            out[j] += c*v
    return {j:v for j,v in out.items() if v}

def primitive(row):
    den = lcm(*(x.denominator for x in row.values()))
    v = {k:int(den*x) for k,x in row.items() if x}
    g = gcd(*v.values())
    if g>1:
        v = {k:x//g for k,x in v.items()}
    return v

class Echelon:
    # Each row represents sum_k a_k x_k + a_{-1} = 0. No particular solution.
    def __init__(self, rows):
        self.by, self.order = {}, {}
        usage = Counter(k for r in rows for k in r)
        for r in sorted(rows,key=len):
            v = self.reduce(r)
            if not v:
                continue
            assert set(v)-{-1}, 'inconsistent affine system'
            p = min((k for k in v if k!=-1),key=lambda k:(usage[k],abs(v[k]),k))
            self.order[p] = len(self.by)
            self.by[p] = v

    def reduce(self,row):
        r = primitive(row)
        while True:
            p = min((k for k in r if k in self.by),key=self.order.get,default=None)
            if p is None:
                return r
            u = self.by[p]
            g = gcd(r[p],u[p])
            r = primitive(linear((u[p]//g,r),(-r[p]//g,u)))

def count(z,y):
    return prod(comb(z.count(c),y.count(c)) for c in A)

def main():
    for path in ('exact/data/machine179.json','constrained/mean-face.json'):
        print(path,sha256((H/path).read_bytes()).hexdigest())
    face = runpy.run_path(str(H/'constrained'/'face_check.py'))
    lp,_,allow = face['exposed'](check_closure=True)
    assert len(lp.var)==39177 and len(allow)==10859
    rows = []
    for r,(lo,hi) in zip(lp.rows,lp.bounds,strict=True):
        if lo != hi:
            continue
        row = {k:x for k,x in r.items() if k in allow}
        if lo: row[-1] = -lo
        rows.append(row)
    E = Echelon(rows)
    assert len(rows)==57799 and len(E.by)==9024
    del rows
    print('PASS affine equations, rank',len(E.by))
    keys = {lp.var[k]:k for k in allow if E.reduce({k:1})}
    by = defaultdict(dict)
    for key,k in keys.items():
        if len(key)!=4:
            continue
        s,b,c,v = key
        by[s,b][c,v if c==-2 else Y[v]] = k
    pure = {ab for ab,r in by.items() if all(c<0 and w!=A for c,w in r)}
    assert len(by)==1049 and len(pure)==926
    print('PASS structurally pure branches',len(pure))

    # Pure aggregate answers give a graph of dimension 125. No prepared
    # coefficient of the aggregates is inferred from individual branch laws.
    graph, groups, middle = [], set(), {}
    full0 = None
    for x,layer in zip(Y,runpy.run_path(
            str(H/'exact'/'reached.py'))['simple']('machine179')['layers'][0],strict=True):
        for c in A:
            mu = Counter({int(s):Q(t) for s,t in layer['next_skip'].items()})
            mu.update({int(s):Q(t) for s,t in layer['next_read'][c].items()})
            assert sum(mu.values())==1 and min(mu.values())>0
            w = x+(c,)
            possible = {y for y in Y if count(w,y)}
            for s in mu:
                if s not in middle: middle[s]=possible.copy()
                else: middle[s].intersection_update(possible)
            if w==A+(0,): full0=dict(mu)
            for b in A:
                z=word(*x,c,b)
                g=(b,z,tuple(sorted(mu.items())))
                if g in groups: continue
                groups.add(g)
                if any((s,t) in by and (s,t) not in pure for s in mu for t in (-1,b)):
                    continue
                assert len(set(z))<5
                sy={y:count(z,y) for y in set(multisets(z,5))}
                for v in set(multisets(z,4)):
                    assert 3*count(z,v)==sum(word(*v,j).count(j)*sy.get(word(*v,j),0) for j in A)
                graph.append(sy)
    assert len(groups)==1070 and len(graph)==911 and len(Echelon(graph).by)==125
    print('PASS aggregate graph rank 125 from 911 groups')
    # The seventh step is also read-optimal. On 012340 the answer 0U_i
    # on skipping b has mass 1/21. It can only come from K[i].
    assert set(full0)=={75,*K.values(),*(s+2 for s in K.values())}
    for i in I:
        y=word(0,*U[i])
        s=K[i]
        assert middle[s]=={y} and [t for t in full0 if y in middle[t]]==[s]
        assert count(A+(0,),y)==1 and y!=A and full0[s]==Q(41,336)
        assert Q(56,21)/full0[s]==Q(896,41)
    print('PASS step seven forces k_i=896/41 on states 20,26,33,44')
    tests=Counter()
    def eq(label,*terms):
        r=E.reduce(linear(*terms))
        assert not r, (label,r)
        tests[label]+=1
    def var(s,b,c,w):
        k=by[s,b].get((c,w))
        assert k is not None, (s,b,c,w)
        return {k:1}
    def S(s,b,w):return var(s,b,-1,w)
    def P(s,b,w):return var(s,b,-2,w)
    one={-1:1}

    # The twenty pure P-only rows use just U. Recover their exact rank
    # independently, and certify that their entries have no parameter.
    pu=[]
    for ab in sorted(pure):
        r=by[ab]
        if all(c==-2 and w in U for c,w in r):
            vals={}
            for (_,v),k in r.items():
                h=E.reduce({k:1})
                assert set(h)=={-1}
                h=E.reduce({k:1,-1:-Q(56,5)})
                if h:
                    eq('fixed U',(1,{k:1}),(-Q(224,5),one))
                    vals[v]=4
                else:
                    vals[v]=1
            pu.append(vals)
    assert len(pu)==20 and len(Echelon(pu).by)==5
    print('PASS pure P_U rank 5 on 20 rows')

    def Delta(*terms):
        coeff=defaultdict(Counter)
        for factor,s,b in terms:
            assert (s,b) in pure
            for (c,w),k in by[s,b].items():
                if c==-2:
                    if w in X: coeff[w][k]+=3*factor
                else:
                    assert c==-1
                    for t in set(w):
                        v=list(w); v.remove(t); v=tuple(v)
                        if v in X: coeff[v][k]-=factor*w.count(t)
        return {w:r for w,r in coeff.items() if E.reduce(r)}

    # Triangle sums M and N. The exact identities give, for components
    # x,y,z, both x+y>=168 and 2(x+y)>=z.
    for i in I:
        for j in set(A)-{i}:
            p,q=N[i] if j==0 else (M[i,j],M[i,j]+1)
            y=word(i,*U[j])
            D=Delta((56,p,-1),(41,q,-1))
            idx={t:word(i,*(set(U[j])-{t})) for t in set(U[j])-{i}}
            assert set(idx.values())==set(D) and len(D)==3
            for t,v in idx.items():
                L,B=[D[w] for w in D if w!=v]
                r=S(q,j,y); u=P(q,j,U[j]); f=P(q,t,v)
                eq('pair sum',(1,L),(1,B),(-168,one),(-205,r),(-123,u),(-123,f))
                eq('pair ratio',(2,L),(2,B),(-1,D[v]),(-369,r),(-246,u),(-369,f))

    # C_j has a fixed n pivot. F_j is a second row supported on the
    # same n and a coordinates, with zero d part.

    all_active=[]
    for i in I:
        J=I-{i}
        C={}
        active=[]
        for j in J:
            s=K[j]
            y=word(i,*U[j])
            q=word(0,*U[j])
            x,l=sorted(J-{j})
            c=C[j]=Delta((41,s,i),(15,s+2,i))
            assert set(c)=={n(i,j),a(i,x),a(i,l),d(x,l),d(i,x),d(i,l)}
            eq('n pivot',(1,c[n(i,j)]),(336,one))
            eq('opposite',(1,c[d(x,l)]),(41,S(s,i,q)))
            active.append((41,S(s,i,q)))
            eq('opposite cap',(41,S(s,i,q)),(41,S(K[i],i,q)),(-336,one))
            f=Delta(*[(-1,s+t,i) for t in (3,4,5)])
            assert set(f)=={n(i,j),a(i,x),a(i,l)}
            z=f[n(i,j)]
            eq('F skip',(1,z),*((-1,S(s+t,i,y))for t in (3,4,5)))
            for x,l in ((x,l),(l,x)):
                ps=linear(*((1,P(s+t,i,a(i,x))) for t in (3,4,5)))
                eq('F component',(1,f[a(i,x)]),(-1,z),(3,ps))
                # z+ps >= 896/45 for both x. No test assumes nonzero
                # mass at any individual skip or prepared entry.
                eq('F positivity',(45,z),(45,ps),(-896,one),
                   (-246,P(s,i,a(i,l))),(-276,P(s+1,i,a(i,l))),
                   (-552,P(s+1,i,d(x,l))),(-552,P(s+1,i,U[j])),
                   (-552,P(s+1,x,d(i,l))),(-552,P(s+1,l,d(i,x))),
                   (-552,S(s+1,j,q)),(-15,S(R[j],i,y)),
                   (-15,P(R[j],i,a(i,x))),(-30,P(R[j],i,a(i,l))))
        for x in J:
            j,l=sorted(J-{x})
            eq('a column',(1,C[j][a(i,x)]),(1,C[l][a(i,x)]),(336,one))
        eq('active opposite',*active,(560,one),(-41,{keys['k',K[i]]:1}),
           *((-41,P(K[i],i,d(i,j))) for j in J))
        all_active.extend(active)
    eq('aggregate without fixed k',*all_active,(-1344,one),
       *((-41,P(K[i],i,d(i,j))) for i in I for j in I-{i}))
    print('PASS exact identities',dict(tests))
    print('PASS finite premises for the real-rank proof 125 + 5 + 4*4 + 2 = 148')

if __name__=='__main__':main()
