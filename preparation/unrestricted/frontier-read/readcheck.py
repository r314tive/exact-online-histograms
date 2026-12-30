"""Independent exact checks for frontier.tex. Pure standard-library Python."""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm,gcd,factorial,prod
from itertools import combinations as pairs,combinations_with_replacement as cwr,permutations,product
from collections import defaultdict, Counter
import json, hashlib, platform, sys
assert __debug__
top=Path(__file__).resolve().parents[2]
def file(rel,asjson=True):
    data=(top/rel).read_bytes()
    print(hashlib.sha256(data).hexdigest(),rel,flush=True)
    return json.loads(data) if asjson else data
print(platform.system(),platform.release(),platform.machine(),sys.version)
text=file('unrestricted/common/frontier.tex',False)
ref=file('exact/data/machine179.json')
first,middle,last=file('unrestricted/search186/uniform190.json')['layers']
axes=file('unrestricted/search186/uniform190-axes.json')
assert first==ref['layers'][0] and [len(first),len(middle),len(last)]==[126,179,190] and len(axes)==284
A=tuple(range(5));I=A[1:];states=range(179); labels=range(190)
word=lambda *letters:tuple(sorted(letters))
omit=lambda *letters:tuple(k for k in I if k not in letters)
Y=tuple(cwr(A,5)); X=tuple(cwr(A,4))
U={i:tuple(j for j in A if i!=j) for i in A}
V=lambda i,j:word(0,0,*omit(i,j))
T=lambda t:(0,0,0,t)
allV={V(i,j) for i,j in pairs(I,2)}
allU=set(U.values())
allT={T(t) for t in I}
s=dict(zip(I,(44,33,26,20)))
alpha=Q(123,112); beta=Q(69,56)
M=lambda i:(s[i],-1)
N=lambda i:(s[i],0)
P=lambda i:(s[i]+1,0)
Qb=lambda i:(s[i]+1,i)
R=lambda i:(s[i]+1,1+i%4)
def clean(r):
    return {k:z for k,z in r.items() if z}
def combine(terms):
    out=defaultdict(int)
    for k,row in terms:
        if k:
            for j,x in row.items():
                out[j]+=k*x
    return clean(out)
def both(*rows): return combine((1,row) for row in rows)
def vec(r,n=179):
    out={int(k):Q(v) for k,v in r.items()}
    assert len(out)==len(r) and all(0<=i<n and z>0 for i,z in out.items())
    return out
def mul(row,y): return sum(x*y.get(i,0) for i,x in row.items())
def linear(row,table):return combine((x,table[i]) for i,x in row.items())
def integers(r):
    if not r:return {}
    m=lcm(*(x.denominator for x in r.values()))
    v={k:x.numerator*(m//x.denominator) for k,x in r.items() if x}
    d=gcd(*v.values())
    return {k:x//d for k,x in v.items()}
def eliminate(rows):
    # Fraction-free sparse echelon, eliminating the greatest column first.
    pivot={}
    for row in rows:
        cur=integers(clean(row))
        while cur:
            j=max(cur)
            if j not in pivot:
                pivot[j]=cur
                break
            p=pivot[j]
            u,v=cur[j],p[j]
            cur=integers(combine(((v,cur),(-u,p))))
    return pivot
def rank(rows): return len(eliminate(rows))
def kernel(rows,cols):
    piv=eliminate(rows)
    for f in set(cols)-piv.keys():
        k={f:1}
        for j,r in sorted(piv.items()):
            v=-Q(mul(r,k),r[j])
            if v:k[j]=v
        assert all(mul(r,k)==0 for r in rows)
        yield integers(k)
B={(w,b):both(vec(d['next_skip']),vec(d['next_read'][b])) for w,d in enumerate(first) for b in A}
assert all(sum(v.values())==1 for v in B.values()) and set().union(*B.values())==set(states)
L={(i,b):vec(x['next_skip'] if b==-1 else x['next_read'][b],190) for i,x in enumerate(middle) for b in (-1,*A)}
r={i:sum(L[i,1].values()) for i in states}
assert min(r.values())>0 and all(sum(L[i,b].values())==r[i]==1-sum(L[i,-1].values()) for i in states for b in A)
hit=lambda inputs:set().union(*(L[i,b] for i in states for b in inputs))
print('seventh read+skip positives',sum(bool(x) for x in L.values()),'no-skip states',sum(t==1 for t in r.values()))
def parse_label(x):
    return {(-1 if c==-1 else c,Y[int(k)]):Q(z) for c in (-1,*A) for k,z in (x['skip'] if c==-1 else x['read'][c]).items()}
base={l:parse_label(x) for l,x in enumerate(last)}
incr={l:{} for l in labels}
for tag,l,c,y,*slopes in axes:
    assert tag==1 and l in labels and c in (*A,-1) and len(slopes)==8 and (c,Y[y]) not in incr[l]
    a=tuple(map(Q,slopes))
    assert sum(a[:4])==sum(a[4:])==0
    incr[l][c,Y[y]]=a
def inputs(c,law):
    return combine((1,{y:v}) for (b,y),v in law.items() if b in (-1,c))
def moments():
    sel=hit((1,2))
    for letters in ((1,2),A):
        h=hit(letters)
        print('letters',letters,'branches',179*len(letters),'labels',len(h),'axis rows',Counter(c for l in h for c,y in incr[l]))
    print('outside restricted inputs 1,2',L[44,0][171],'on label 171, skip increments',[(y,tuple(map(str,a))) for (c,y),a in incr[171].items() if c==-1])
    assert len(sel)==151 and all(c not in (-1,0) for l in sel for c,y in incr[l])
    out={l:inputs(0,base[l]) for l in sel}
    assert all(sum(x.values())==1 for x in out.values())
    dist={(i,b):linear(L[i,b],out) for i in states for b in (1,2)}
    diff={i:combine(((1/r[i],dist[i,1]),(-1/r[i],dist[i,2]))) for i in states}
    g={c:{i:sum(y.count(c)*v for y,v in a.items()) for i,a in diff.items()} for c in A}
    BB=list(B.values())
    C={c:[clean({i:x*g[c][i] for i,x in row.items()}) for row in BB] for c in A}
    assert all(mul(row,r)==(int(c==1)-int(c==2))*Q(5,8) for c in A for row in C[c])
    AA=BB+C[0]
    assert rank(BB)==139 and rank(AA)==173
    K=list(kernel(AA,states));assert len(K)==6
    J=(24,30,36,38,46,108,113)
    assert all(r[j]==1 for j in J)
    Kt=[{j:k.get(j,0) for j in J} for k in K]
    rel,=kernel(Kt,J)
    if sum(rel.values())<0:rel={j:-t for j,t in rel.items()}
    assert set(rel)==set(J) and min(rel.values())>0
    assert rank(AA+[{j:1} for j in J])==179
    assert all(rank([clean({s:z for s,z in row.items() if s!=j}) for row in Kt])==6 for j in J)
    print('K^T restricted to J, integer basis',[[k[j] for j in J] for k in Kt])
    print('positive primitive relation',[rel[j] for j in J])
    print('ranks B,A and J augmented',rank(BB),rank(AA),rank(AA+[{j:1} for j in J]))
    nonzero=set().union(*kernel(BB,states))
    subset=[{k:v for k,v in x.items() if k in nonzero} for x in BB]
    assert (len(nonzero),rank(subset))==(74,34)
    print('B variable component',len(nonzero),rank(subset),'indices',sorted(nonzero))
    check={(i,j):rank(BB+C[i]+C[j]) for i,j in pairs(A,2)}
    print('two-contrast ranks',check);assert set(check.values())=={179}
    unknown=set(states);rounds=[]
    while unknown:
        piv={}
        for w,m in B.items():
            terms=defaultdict(list)
            for i in unknown&m.keys():
                for b in (1,2):
                    for y in dist[i,b]:
                        terms[y].append((i,b))
            for y,e in terms.items():
                if len(e)==1:
                    piv.setdefault(e[0][0],set()).add((Y[w[0]]+(w[1],),e[0][1],y))
        assert piv
        rounds.append(len(piv))
        unknown.difference_update(piv)
    print('support rounds',rounds,'last state',list(piv),'first pivot available',min(piv[23]))
    assert rounds==[133,34,11,1] and any(w==(0,0,0,1,2,3) and y==(0,0,1,2,3) for w,b,y in piv[23])
    print('PASS moments',flush=True)
if __name__=='__main__':moments()
