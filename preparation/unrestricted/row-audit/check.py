"""Audit static187 row edits. Standard library only, input JSON only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as cwr, product
from math import comb, lcm, prod, factorial
from pathlib import Path
import json, os, platform, sys
if not __debug__: raise SystemExit('use python3 -IBS check.py')
print(platform.platform(),sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
base=Path(__file__).resolve().parents[1]
def read(name,expected=None):
    raw=(base/name).read_bytes()
    dig=sha256(raw).hexdigest()
    if expected: assert expected==dig
    def unique(kv):
        assert len(dict(kv))==len(kv)
        return dict(kv)
    print(dig,name)
    return json.loads(raw,object_pairs_hook=unique)
original=read('../exact/data/machine179.json','954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0')
first,second,_=read('refute180/step186/static187.json','7f0f02c75da2e1a3ceeb128e7dd903e87ca7b5e2b47a91052d453cf0ec295f54')['layers']
assert first==original['layers'][0]
A=range(5)
I=range(1,5)
X=list(cwr(A,4))
Y=list(cwr(A,5))
def sort(w):return tuple(sorted(w))
def U(i):return tuple(x for x in A if x!=i)
def V(i,j):return (0,0)+tuple(x for x in I if x not in (i,j))
def star(i):return {V(i,j) for j in I if i!=j}
K=dict(zip(I,(44,33,26,20)))
W=dict(zip(I,(153,113,110,108)))
N={(s,0) for s in K.values()}
E=N|{(s,-1) for s in K.values()}|{(s+1,b) for s in K.values() for b in A}
special={s for s,b in E}
def h(i):return K[i]+1,-1
def R(i,j):return K[i]+1,j
def aux(i):return {(K[i]+d,0) for d in range(2,6)}|{(W[i],0)}
def table(layer,prefix='next_'):
    return {(s,b):{int(l):Q(p) for l,p in v.items()} for s,r in enumerate(layer)
            for b,v in zip(range(-1,5),[r[prefix+'skip'],*r[prefix+'read']],strict=True)}
T=table(second)
T0=table(first)
@cache
def mu(w):
    a=Y.index(sort(w[:5]))
    r=Counter()
    for b in (-1,w[-1]):
        for s,m in T0[a,b].items():
            assert m>0 and (m*672).denominator==1
            r[s]+=int(m*672)
    assert sum(r.values())==672
    return r
hist=[y+(c,) for y in Y for c in A]
plain=[mu(w) for w in hist if not set(mu(w))&special]
assert len(plain)==561 and set().union(*plain)==set(range(179))-special
def word(t):return tuple(map(int,t))
ws=list(map(word,['002344','001344','001244','001233','012344','001234']))
Z=Counter()
for w in ws[:-1]: Z.update(mu(w))
Z.subtract(mu(ws[-1]))
assert min(Z.values())>=0
assert {s:m for s,m in mu(ws[-1]).items() if s in special}=={s:82 for s in K.values()}
for i,s in K.items():
    assert Z[s]==0 and Z[s+1]==92
    assert {t:m for t,m in mu(ws[i-1]).items() if t in special}=={s:82,s+1:92}
print('PASS signed histories and the 561 controls covering 171 ordinary states')
uses=defaultdict(set)
pos={z:set(X+Y) for z in T}
for z,r in T.items():
    for l,m in r.items():
        assert m>0
        if z not in N:uses[l].add(z)
for w,b in product(hist,A):
    wb=sort(w+(b,))
    ok=set(choose(wb,4))|set(choose(wb,5))
    for s in mu(w):
        for d in (-1,b):pos[s,d]&=ok
@cache
def bans(l,x):return {z for z in uses[l] if x not in pos[z]}
units={**dict(zip(range(126,132),sorted({V(*e) for e in choose(I,2)}))),
       134:U(4),135:U(3),137:U(2),139:U(1)}
for l,v in units.items():
    assert {x for x in X+Y if len(bans(l,x))<3}=={v}
for i,l in zip(I,[29,23,21,20]):
    x,y,z=U(i)[1:]
    out=(0,)+U(i)
    used=set()
    for wb in [(0,0,0,0,x,y,z),(0,0,0,x,x,z,y),(0,0,0,y,y,z,x)]:
        m=mu(wb[:6])
        rows={(s,a) for s in m for a in (-1,wb[-1])}
        assert not rows&(N|used)
        used|=rows
        assert sum(m[s]*T[s,a].get(l,0) for s,a in rows)==72
        assert Counter(choose(sort(wb),5))[out]==6 and i not in wb
        assert all(len(bans(k,out))>=3 for r in rows for k in T[r] if k!=l)
    units[l]=out
print('PASS ten prepared units and four skip units, all N free and ANY two other edits')
B3={h(2),h(3),R(3,1)}
B4={h(4),R(4,2),R(4,3)}
assert len(B3|B4|aux(1)|aux(2)|aux(4))==21
for l in range(166):
    if l<162:assert len(uses[l]-E)>=3
    else:assert len(uses[l]-E-B3-B4)>=2
    for i in I:
        assert pos[h(i)]==star(i)|{U(i),(0,)+U(i)}
        for v in star(i):
            if l>=162:assert len(bans(l,v)-B3-B4)>=2
            if l>=162 or l in units:continue
            assert all(len(bans(l,v)|bans(l,y))>=3 for y in pos[h(i)]-{v})
            assert all(len(bans(l,v)|bans(l,y))>=3 for y in set().union(*(star(j) for j in I))-{v})
def could(l,v):return units[l]==v if l in units else len(bans(l,v))<3
def weighted(row,v):return sum(m for l,m in T[row].items() if could(l,v))
def scaled(s,l):return Q(45,2)*T[s].get(l,0)
for i,l,m in [(1,29,9),(1,130,Q(9,2)),(2,127,7),(4,126,7)]:
    z=K[i]+2,0
    assert scaled(z,l)==m and sum(scaled(t,l) for t in aux(i)-{z})==4*m
assert T[h(1)]=={186:Q(24,69)}
for i,vals in zip([2,3,4],[(4,5,2),(0,2,7),(5,4,0)]):
    assert set(T[h(i)])<=set(units)
    assert 69*sum(T[h(i)].values())==24
    assert tuple(69*weighted(h(i),V(i,j))for j in I if j!=i)==vals
# A direct test of the two forced-activity blocks. None denotes a row outside both.
def guard(edits,i):
    left=K[i]+2,0
    return left not in edits or not (edits & (aux(i)-{left}))
def forced(edits):
    return (not edits&B3 and guard(edits,1),not edits&B4 and guard(edits,2) and guard(edits,4))
pool=list(B3|B4|aux(1)|aux(2)|aux(4))+[None,None]
assert all(any(forced({x})) for x in pool)
assert {frozenset(z) for z in choose(pool,2) if not any(forced(set(z)))}=={frozenset(t) for t in product(B3,B4)}
print('PASS 166 exclusions, h rigidity, auxiliary contributions, only 9 candidate pairs')
C={}; a={}
for i,s in K.items():
    assert len(T[s,0])==len(T[s+1,0])==1
    assert set(T[s+2,0])<=set(units)
    zs=[]
    for j in I:
        if i==j:continue
        v=V(i,j)
        w=v+(j,j)
        m=mu(w)
        assert {k:u for k,u in m.items() if k in special}=={s:82,s+1:92}
        assert i not in w
        assert [Counter(choose(sort(w+(b,i)),5))[sort(v+(i,))] for b in (0,j)]==[3,1]
        assert weighted((s,j),v)==0
        d=170+5*(i-1)
        assert {l for l in T[R(i,j)] if could(l,v)}=={d}
        assert 69*T[R(i,j)][d]==[2,3,5,5][i-1]
        assert set(T[R(i,j)])-{d}<=set(range(162))
        z=Q()
        for k,r in m.items():
            if k in special:continue
            for b,sign in [(0,1),(j,-1)]:
                for l,t in T[k,b].items():
                    if could(l,v):
                        assert units[l]==v
                        z+=sign*r*t
        zs.append(str(z))
        C[i,j]=18-Q(3,4)*z
        a[i,j]=Q(45,2)*weighted((s+2,0),v)
    print('PASS z',i,', '.join(zs))
assert [C[e] for e in sorted(C)]==[Q(9,2),3,12,12,12,0,12,0,12,10,12,0]
assert [C[i,j]+C[j,i]+a[i,j]+a[j,i] for i,j in choose(I,2)]==[21,Q(39,2),23,18,19,19]
print('PASS all C and pair sums, no expanded elimination')
def bound(s,b):
    return max(18-s+(b==0),[18,16,15,14][min(b,3)])
low=[min(bound(s,b) for s in range(5) for b in range(k+1) if s+b<=k) for k in range(8)]
assert low==[19,18,17,16,16,15,15,14]
print('PASS budget arithmetic conditional on the written case bounds',low)

# Upper bounds: derive target laws by enumerating positional subsets of w+c.
idx={y:k for k,y in enumerate(Y)}
vc={v:[idx[sort(v+(c,))] for c in A] for v in X}
@cache
def law(w):
    laws=[Counter(idx[y] for y in choose(sort(w+(c,)),5)) for c in A]
    skip=laws[0]
    for r in laws[1:]:skip=skip&r
    cells={(-1,y):t for y,t in skip.items()}
    for c,r in enumerate(laws):
        for y,t in (r-skip).items():cells[c,y]=t
    peak=sum(min(cells.get((c,y),0) for c,y in enumerate(js)) for js in vc.values())
    return cells,comb(len(w)+1,5),peak
def d2016(w,b,i,j):
    if len(set(w))==5:
        r=next(k for k in A if w.count(k)==2)
        if r==0:return 136 if b==0 else 24
        return (64 if w[-1] in (0,r) else 32) if b==r else 0
    if len(set(w))==4 and w.count(0)>=2:
        t=next(k for k in I if k not in w)
        return w.count(0)*(8*(i==t)+(16+2*(j==t) if b==0 else 7 if b==t else 8))
    return 0
def flatten(layer):
    assert all(len(r['read'])==5 for r in layer)
    return [{(c,int(y)):Q(t) for c,cells in enumerate([r['skip'],*r['read']],-1)
             for y,t in cells.items()} for r in layer]
def checklayer(layer,trans,cap):
    for s,r in enumerate(layer):
        assert all(m>0 and (c<0 or c in Y[y]) for (c,y),m in r.items())
        for b in range(-1,5):
            assert all(0<=l<cap and t>0 for l,t in trans[s,b].items())
            assert sum(t for (c,y),t in r.items() if c==b)==sum(trans[s,b].values())
            if b>=0:assert sum(trans[s,b].values())+sum(trans[s,-1].values())==1
def checklaw(freq,vec,w,scale):
    val=Counter()
    for l,a in freq.items():
        for key,x in vec[l].items():val[key]+=a*x
    tgt,n,peak=law(sort(w))
    assert val.keys()==tgt.keys() and all(val[t]*n==scale*m for t,m in tgt.items())
    return peak
mid=flatten(second)
top=flatten(first)
checklayer(top,T0,179)
checklayer(mid,T,187)
for k,y in enumerate(Y):checklaw({k:1},top,y,1)
for w in hist:checklaw(mu(w),mid,w,672)
assert set().union(*(mu(w) for w in hist))==set(range(179))
print('PASS all 126 + 630 histories at steps 6 and 7')
def verify(name,nmods,hmods,price,tv):
    raw=read('slicelower/'+name+'.json')
    triples=read('slicelower/'+name+'-axes.json')
    a,b,c=raw['layers']
    assert len(b)==179
    assert raw['k']==5 and a==first and flatten(b)==mid and len(c)==187
    tr=table(b)
    checklayer(mid,tr,187)
    mods={z for z in T if T[z]!=tr[z]}
    assert mods=={(K[i],0) for i in nmods}|{h(i) for i in hmods}
    central=flatten(c)
    axes=[{} for l in c]
    for t,l,ch,y,*vals in triples:
        assert t==1 and l in range(187) and len(vals)==8 and (ch,y) in central[l]
        vec=tuple(map(Q,vals))
        assert ch in range(-1,5) and (ch,y) not in axes[l] and sum(vec[:4])==sum(vec[4:])==0
        axes[l][ch,y]=vec
    D=lcm(*(x.denominator for r in [*central,*tr.values()] for x in r.values()),
          *(x.denominator for r in axes for t in r.values() for x in t))
    def scale(x):return x.numerator*(D//x.denominator)
    tr={z:{l:scale(x) for l,x in r.items()} for z,r in tr.items()}
    zero=(0,)*8
    scenarios=list(product(range(4),repeat=2))
    changes=[set(),set()]
    prep=[]
    slope=0
    for l,r in enumerate(central):
        assert all(0<=y<126 and (ch==-1 or ch in Y[y]) and t>0 for (ch,y),t in r.items())
        central[l]={t:scale(x) for t,x in r.items()}
        ax=axes[l]={t:tuple(map(scale,v)) for t,v in axes[l].items()}
        for ch in A:
            obs=[tuple(x+y for x,y in zip(ax.get((-1,k),zero),ax.get((ch,k),zero))) for k in {y for b0,y in ax}]
            for u in (0,1):
                diff=max(sum(abs(z[s]-z[t]) for z in obs) for s,t in choose(range(4*u,4*u+4),2))
                if diff:changes[u].add(l)
                if u:slope=max(slope,diff)
        possible={v:set(A) for v in X}
        credit=[]
        for i,j in scenarios:
            out=central[l].copy()
            for t,v in ax.items():out[t]+=v[i]+v[j+4]
            assert min(out.values())>=0
            assert all(sum(x for (tag,y),x in out.items() if tag in (-1,ch))==D for ch in A)
            mass=0
            for v,cs in possible.items():
                amounts=[out.get((ch,y),0) for ch,y in enumerate(vc[v])]
                lowval=min(amounts)
                cs.intersection_update(ch for ch,x in enumerate(amounts) if x==lowval)
                mass+=lowval
            credit.append(mass)
        assert all(possible.values())
        prep.append(credit)
    assert (len(changes[0]),len(changes[1]),len(set.union(*changes)))==(price,8,21)
    assert Q(slope,2*D)==Q(tv)
    reached=set()
    totals=Counter()
    peakvalue=0
    denom=672*D*D
    for w in hist:
        mult=120//prod(factorial(w[:5].count(x)) for x in A)
        for b0 in A:
            freq=Counter()
            for s,m in mu(w).items():
                for x in (-1,b0):
                    for l,p in tr[s,x].items():freq[l]+=m*p
            reached.update(freq)
            assert sum(freq.values())==672*D
            peak=checklaw(freq,central,w+(b0,),denom)
            acc=defaultdict(int)
            for l,m in freq.items():
                for t,v in axes[l].items():
                    for d,x in enumerate(v):
                        if x:acc[t,d]+=m*x
            assert not any(acc.values())
            for a0,(i,j) in enumerate(scenarios):
                loss=36*peak*denom-2016*sum(m*prep[l][a0] for l,m in freq.items())
                assert loss==denom*d2016(w,b0,i+1,j+1)
                totals[i,j]+=mult*loss
                peakvalue=max(peakvalue,loss)
    assert reached==set(range(187))
    assert {Q(t,2016*denom*5**7) for t in totals.values()}=={Q(48,15625)}
    assert Q(peakvalue,2016*denom)==Q(17,252)
    print('PASS',name,'rows',sorted(mods),'p / full',price,21,'Lq',tv,
          '3150 x 16 deficits, mean 48/15625, peak 17/252, all stops')
    return len(mods),price
cases=[('fixed19',[],[],19,'1/50'),('one18',[2],[],18,'1/46'),
       ('two17',[2],[4],17,'1/46'),('three16',[2,4],[4],16,'3/130'),
       ('five15',[1,2,4],[1,4],15,'3/118'),('seven14',I,[1,2,4],14,'3/122')]
pairs=[verify(*case) for case in cases]
assert [min(price for d,price in pairs if d<=k) for k in range(8)]==low
print('PASS exact upper curve',low)
