"""Finite inputs for the query arguments. No project imports, solver or search."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations,combinations_with_replacement
from collections import Counter,defaultdict
from hashlib import sha256
import sys,os,platform,json,gzip,math
assert __debug__
print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
U=Path(__file__).resolve().parents[2]
def inp(path):
    b=(U/path).read_bytes()
    print(sha256(b).hexdigest(),path)
    return b
for name in ['stop-seven/joint.tex','common/common.tex','shorter-q/rank.tex','shorter-q/sensitivity.tex']:
    inp(name)
doc,raw=json.loads(gzip.decompress(inp('confined188/cap.json.gz')))
first,mid,last=doc['layers']
assert [len(x)for x in [first,mid,last]]==[126,179,188]
assert first==json.loads(inp('../exact/data/machine179.json'))['layers'][0]
A=range(5)
Y=list(combinations_with_replacement(A,5));num={y:k for k,y in enumerate(Y)}
def word(v):return tuple(sorted(v))
def add(v,c):return num[word((*v,c))]
def parse(t):return tuple(map(int,t))
def base(l):return 167+5*(l-1)
def K(i):return (44,33,26,20)[i-1]
M=[Q(0),Q(53,3),Q(27),Q(27),Q(27)]
I=range(1,5)
Xids={177,178,182,183};Rids={167,168,172,173}
target=Xids|Rids
def channels(row):
    yield -1,row['next_skip']
    yield from enumerate(row['next_read'])
def flow(row,c):
    out=Counter()
    for d in [row['next_skip'],row['next_read'][c]]:
        for j,y in d.items():
            assert Q(y)>0
            out[int(j)]+=Q(y)
    assert sum(out.values())==1
    return out
mu=[flow(row,c)for row in first for c in A]
assert {s for r in mu for s in r}==set(range(179))
col=defaultdict(dict)
for s,r in enumerate(mid):
    for c,w in channels(r):
        for j,y in w.items():
            assert Q(y)>0
            col[int(j)][s,c]=Q(y)
assert set(col)==set(range(188))
for i in I:
    e=base(i)
    assert col[e]=={(K(i),0):M[i]*Q(2,123)}
    assert col[e+1]=={(K(i)+1,0):Q(45,69)}
    print('k',i,'columns',e,e+1,'weights',str(M[i]),45)
# k_i is supported on just two columns, on the b=0 channel.
pairs=Counter()
for r,b in product(mu,A):
    ki=set()
    for i in I:
        e=base(i)
        ki.add(sum(a*r[s] for (s,c),a in col[e].items()if c==b)/M[i]
             -sum(a*r[s] for (s,c),a in col[e+1].items()if c==b)/45)
    assert len(ki)==1
    pairs[ki.pop()]+=1
print('3150 identical k_i dot products',pairs)
assert pairs=={Q():3145,Q(1,504):5}
N=(Q(),)*9
ax={(l,c,y):tuple(map(Q,u))for t,l,c,y,*u in raw}
assert len(ax)==len(raw)
cells={}
for l,row in enumerate(last):
    for c,d in [(-1,row['skip']),*enumerate(row['read'])]:
        for y,w in d.items():
            v=(Q(w),*ax.pop((l,c,int(y)),N[1:]))
            assert sum(v[1:5])==sum(v[5:])==0
            assert v[0]+min(v[1:5])+min(v[5:])>=0
            cells[l,c,int(y)]=v
assert not ax
def O(l,c,y):return tuple(a+b for a,b in zip(cells.get((l,-1,y),N),cells.get((l,c,y),N)))
def mincell(l,c,y):
    v=cells[l,c,y]
    return v[0]+min(v[1:5])+min(v[5:])
lips={}
for l in range(188):
    support={y for s,c,y in cells if l==s}
    obs={c:[O(l,c,y)for y in support]for c in A}
    assert all(tuple(map(sum,zip(*seq)))==(1,*N[1:]) for seq in obs.values())
    def slope(a):
        return max(sum(abs(v[i]-v[j])for v in seq)/2
                   for seq in obs.values()for i,j in combinations(range(a,a+4),2))
    lips[l]=(slope(1),slope(5))
P={l for l,(p,q)in lips.items()if p}
G={l for l,(p,q)in lips.items()if q}
print('observable p labels',sorted(P),'q labels',sorted(G))
assert (len(P),G,P&G)==(14,target,{168})
B0,r0=Q(9,212),Q(1,36)
assert max(v[0]for v in lips.values())==lips[170][0]==Q(1,7)
assert max(v[1]for v in lips.values())==lips[167][1]==B0
assert lips[168]==(Q(7,270),Q(1,60))
assert max(lips[l][1]for l in Xids)==lips[177][1]==r0
assert B0-r0==Q(7,477)
for l in sorted(G):
    out='00004' if l in (177,178) else '00003'
    y=num[parse(out)]
    v=O(l,0,y)
    assert v[7]!=v[5]
    print('q witness at p=e1 input 0',l,out,str(v[7]-v[5]),'p,q slopes',*map(str,lips[l]))
v=O(168,0,num[parse('00024')])
print('168 p3-p1 at 00024',str(v[3]-v[1]))
assert abs(v[3]-v[1])==Q(2,135)
d={''.join(map(str,Y[y])):v[7]-v[5]for y in range(len(Y))if (v:=O(177,2,y))[7]!=v[5]}
assert d=={'00012':Q(2,108),'00022':Q(-3,108),'00024':Q(1,108)}
print('177 q3-q1 at input 2',d)
# Each action changes a complete preparation, or a skip.
def moves(i,s):
    j=base(i)
    return [(j,s/M[i]),(j+1,-s/Q(45))]
def patches(plan):
    delta=Counter()
    for i,j,scale,positive,negative in plan:
        for l,w in moves(i,scale)+moves(j,-scale):
            for text,sign in [(positive,1),(negative,-1)]:
                t=parse(text)
                if len(t)==5:delta[l,-1,num[t]]+=w*sign
                else:
                    for c in A:delta[l,c,add(t,c)]+=w*sign
    return delta
X=patches([(3,4,27,'0001','0002')])
R=patches([(1,2,1,'0003','0004')])
Z=patches([(1,4,1,'0003','00023'),(2,3,1,'0004','00014')])
assert not X.keys() & Z.keys() and not X.keys() & R.keys()
for name,delta,ids in [('X',X,Xids),('Y',Z,G),('R',R,Rids)]:
    assert {l for l,c,y in delta}==ids
    mr=min(mincell(l,c,y) for l,c,y in delta if c!=-1)
    assert mr>=Q(1,18)
    sk=[mincell(l,c,y) for l,c,y in delta if c==-1]
    if sk:assert min(sk)>=Q(4,135)
    tv=Q()
    for l,c in product(ids,A):
        vals=[delta[l,-1,y]+delta[l,c,y] for y in range(len(Y))]
        assert sum(vals)==0
        tv=max(tv,sum(map(abs,vals))/2)
        if c==0:assert any(vals)
    assert tv== (1 if name=='X' else Q(3,53))
    print(name,'minimum read',mr,'minimum skip',min(sk)if sk else '-', 'TV norm',tv)
assert X[177,2,num[parse('00012')]]==1 and X[177,2,num[parse('00022')]]==-1
eta=Q(1,1000)
assert Q(7,4)*eta*Q(3,53)<(B0-r0)/4
assert Q(7,270)+Q(1,60)+Q(7,4)*eta*Q(3,53)<Q(1,7)
assert Q(1,60)+Q(7,4)*eta*Q(3,53)<B0
assert r0+eta<B0
# A few direct evaluations of the Lagrange formulas used for omitting the known point.
def binq(x,k):
    return math.prod(x-v for v in range(k))/Q(math.factorial(k))
def nodes(d,m):
    if m==1:yield (d,)
    else:
        for i in range(d+1):
            for tail in nodes(d-i,m-1):yield (i,*tail)
for d in range(1,6):
    pts=list(nodes(d,4))
    assert len(pts)==math.comb(d+3,3)
    def lag(a,q):return math.prod(binq(d*x,k) for k,x in zip(a,q))
    for b in pts:
        q=tuple(Q(x,d) for x in b)
        assert all(lag(a,q)==int(a==b)for a in pts)
    for q in [(Q(1,4),)*4,(Q(0),Q(1,7),Q(2,7),Q(4,7)),(Q(1),0,0,0)]:
        assert sum(lag(a,q) for a in pts)==1
        if all((d*Q(x)).denominator==1 for x in q):a=tuple(int(x*d) for x in q)
        else:
            i=next(i for i,x in enumerate(q) if (d*Q(x)).denominator!=1)
            a=tuple(d*int(j==i)for j in range(4))
        assert lag(a,q)
    print('D',d,'M',len(pts),'known-price tests',len(pts)-1)
print('PASS')
