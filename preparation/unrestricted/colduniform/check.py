"""Small independent check of the uniform190 data and fixed-branch premises.
Local input files only. No imports from the project or third-party modules.
"""
import os, sys, math, json, hashlib, platform
from pathlib import Path
from itertools import combinations as choose, combinations_with_replacement as cwr
from itertools import permutations, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
if not __debug__:
    raise RuntimeError('Assertions required')
print(platform.platform(), platform.machine(), sys.version.split()[0], 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'))
base = Path(__file__).resolve().parents[1]
def unique(entries):
    assert len(dict(entries)) == len(entries)
    return dict(entries)
def read(path):
    data = path.read_bytes()
    print(hashlib.sha256(data).hexdigest(), path.name)
    return json.loads(data, object_pairs_hook=unique)
l0, l1, l2 = read(base/'search186'/'uniform190.json')['layers']
axes = read(base/'search186'/'uniform190-axes.json')
ref = read(base.parent/'exact'/'data'/'machine179.json')['layers']
assert [len(x) for x in (l0,l1,l2)] == [126,179,190] and l0 == ref[0]
assert sum((a['read'],a['skip'])!=(b['read'],b['skip']) for a,b in zip(l1,ref[1],strict=True)) == 48
A = tuple(range(5))
I = A[1:]
Y = tuple(cwr(A,5))
U = {c:tuple(j for j in A if j!=c) for c in A}
K = {1:44,2:33,3:26,4:20}
al, be = Q(123,112), Q(69,56)
def word(*v):return tuple(sorted(v))
def V(i,j):return (0,0,*(t for t in I if t not in (i,j)))
def T(j):return (0,0,0,j)
def k(i):return 170+5*(i-1)
def M(i):return K[i],-1
def N(i):return K[i],0
def P(i):return K[i]+1,0
def B(i):return K[i]+1,i
def R(i,c):return K[i]+1,c
def combine(*terms):
    out = Counter()
    for factor, value in terms:
        for t,x in value.items():out[t] += factor*x
    return Counter({t:x for t,x in out.items() if x})
def clean(value):return Counter({t:x for t,x in value.items() if x})
def mass(value):
    totals={sum(x for (c,v),x in value.items() if c<0 or c==d) for d in A}
    assert len(totals)==1
    return totals.pop()
def prep(value):return sum(x for (c,v),x in value.items() if c==-2)
def free(value):return Counter({(c,v):x for (c,v),x in value.items() if c>=0})
def joint(value):
    out=Counter()
    for (c,v),x in value.items():
        for d in (A if c==-2 else [c]):out[d,v]+=x
    return clean(out)
def observed(value):
    out=Counter()
    for (c,v),x in joint(value).items():
        if c<0:
            for d in A:out[d,v]+=x
        else:out[c,word(*v,c)]+=x
    return clean(out)
def addr(c,index):
    assert 0<=index<len(Y) and c in (-1,*A)
    y=list(Y[index])
    if c>=0:y.remove(c)
    return c,tuple(y)
def raw(row):
    assert len(row['read'])==5
    out=Counter()
    for c,rr in enumerate([row['skip'],*row['read']],-1):
        for t,x in rr.items():
            assert Q(x)>0 and t==str(int(t))
            out[addr(c,int(t))]+=Q(x)
    return out
def spf(jointrow):
    assert min(jointrow.values())>=0 and mass(jointrow)==1
    out=jointrow.copy()
    for v in {v for c,v in jointrow if c>=0}:
        t=min(jointrow[c,v] for c in A)
        if t:
            out[-2,v]=t
            for c in A:out[c,v]-=t
    assert joint(out)==jointrow
    return clean(out)
def sup(row,c):return {v for d,v in row if d==c and row[d,v]}
def disjoint(r,s):return any(not (sup(r,c)&sup(s,c)) for c in A)
def letter(j):return tuple(Q(int(j==i)) for i in I)
bar=(Q(1,4),)*4
vertices=[letter(u) for u in I]
raw2=list(map(raw,l2))
atoms=list(map(spf,raw2))
prefix=[list(map(lambda t:spf(raw(t)),b)) for b in (l0,l1)]
for layer,projections in zip((l0,l1),prefix):
    for t,b in zip(layer,projections):
        for c,row in enumerate([t['next_skip'],*t['next_read']],-1):
            assert all(Q(v)>0 for v in row.values())
            assert sum(map(Q,row.values()))==sum(v for (d,y),v in joint(b).items() if d==c)
tr={(s,c):{int(j):56*Q(x) for j,x in row.items()} for s,t in enumerate(l1)
    for c,row in enumerate([t['next_skip'],*t['next_read']],-1) if row}
assert len(tr)==1046 and set.union(*(set(t) for t in tr.values()))==set(range(190))
def branch(ab,rows):return combine(*((x,rows[t]) for t,x in tr[ab].items()))
C={ab:branch(ab,atoms) for ab in tr}
for ab,row in C.items():
    assert mass(row)==sum(tr[ab].values())
    for v in {v for c,v in row if c>=0}:assert min(row[c,v] for c in A)==0
varying={i:[Counter() for u in I] for i in range(170,190)}
seen=set()
for a,i,c,j,*xs in axes:
    assert a==1 and i in varying and (i,c,j) not in seen and len(xs)==8
    seen.add((i,c,j))
    ps,qs=list(map(Q,xs[:4])),list(map(Q,xs[4:]))
    assert sum(ps)==sum(qs)==0
    qlabel=(i-170)%5 in (1,2)
    assert (any(ps),any(qs))==(not qlabel,qlabel)
    for t,d in enumerate(qs if qlabel else ps):varying[i][t][addr(c,j)]+=d
corners={}
for i,axes_i in varying.items():
    values=[spf(combine((1,raw2[i]),(1,d))) for d in axes_i]
    assert combine(*((Q(1,4),r) for r in values))==atoms[i]
    assert all(set(r)<=set(atoms[i]) for r in values)
    corners[i]=values
print('PASS normalized rows, 1046 positive branches, 190 reached columns,', len(seen), 'axes, common minima on all labels and branches')
def tv(a,b):
    keys=set(a)|set(b)
    return max(sum(abs(a[d,y]-b[d,y]) for d,y in keys if d==c)/2 for c in A)
qslopes=[]
for i in I:
    h=k(i)
    for j,wanted in enumerate([{M(i):24/al},{N(i):Q(65,2)/al},{P(i):45/be},{B(i):45/be},
                                {N(i):5/al,**{R(i,t):5/be for t in I if t!=i}}]):
        assert {ab:row[h+j] for ab,row in tr.items() if h+j in row}==wanted
    for j in (1,2):
        vals=list(map(observed,corners[h+j]))
        qslopes.append(max(tv(a,b) for a,b in choose(vals,2)))
assert qslopes==[Q(1,10),Q(13,180),Q(7,65),Q(7,90),Q(7,65),Q(7,90),Q(3,65),Q(1,30)]
print('PASS special transition weights and observable q slopes', *qslopes)
def star(p):
    return {(i,c,j):p[j-1]+int(j==c)*p[i-1] if i!=c else Q() for i,j in permutations(I,2) for c in I}
def core(i,y,reverse):
    row=Counter()
    for j in I:
        if i==j:continue
        s,t=(j,i) if reverse else (i,j)
        for c in I:row[c,V(i,j)]=2*y[s,c,t]
        row[0,V(i,j)]=sum(row[c,V(i,j)] for c in I)/4
        row[-2,V(i,j)]=Q(3,2)-row[0,V(i,j)]
    for c in A:
        plain=Q(1,2) if c==0 else 2*int(c==i)
        row[c,U[i]]=2-plain if reverse else plain
    assert min(row.values())>=0 and mass(row)==(6 if reverse else 5)
    return clean(row)
for i in I:
    h=k(i)
    D0=combine((24,atoms[h]),(-1,core(i,star(bar),True)))
    A0=combine((45,atoms[h+3]),(-1,core(i,star(bar),False)))
    assert min(D0.values())>=0 and mass(D0)==18 and mass(A0)==40
    assert {t:v for t,v in A0.items() if v<0}=={(c,U[i]):-Q(1,2) for c in (0,i)}
    for t,p in enumerate(vertices):
        D=core(i,star(p),True)
        a=core(i,star(p),False)
        assert combine((24,corners[h][t]),(-1,D))==D0
        assert combine((45,corners[h+3][t]),(-1,a))==A0
        assert combine((5,corners[h+4][t]))==a
print('PASS D, A and both constant differences in all p vertices')
for t,q in enumerate(vertices):
    deviations=[]
    for i in I:
        h=k(i)
        deltaN=combine((Q(65,2),corners[h+1][t]),(-Q(65,2),atoms[h+1]))
        deltaP=combine((45,corners[h+2][t]),(-45,atoms[h+2]))
        jointDelta=combine((1,deltaN),(1,deltaP))
        assert not joint(jointDelta) and prep(jointDelta)==Q(1,4)-q[i-1]
        deviations.append((1,deltaN))
    allN=combine(*deviations)
    assert not joint(allN) and prep(allN)==0
print('PASS q-dependent N + P* and sum N cancellations including actual preparation')
# F-support checks at the center automatically constrain every corner because
# every corner SPF is nonnegative and their average is the center.
sel_pairs={1:(2,3),2:(1,4),3:(4,1),4:(3,2)}
def Yih(i,h):return word(i,*U[h])
Z={1:(65,2),2:(88,1),3:(73,4),4:(76,3)}
Zp={i:(s+1,b) for i,(s,b) in Z.items()}
diag=[(119,1),(129,2),(132,3),(141,4)]
ext=[(22,4),(75,-1),*Z.values(),*Zp.values(),*((75,i) for i in I),*((132+2*i,-1) for i in I)]
universe=set(range(157))-{49}
pure=[ab for ab,rr in tr.items() if set(rr)<=universe and
      all(not(C[ab][-1,Yih(i,0)] and C[ab][-1,Yih(i,h)]) for i,(_,h) in sel_pairs.items())]
assert len(pure)==923
assert all(max(tr[ab])<170 for ab in pure+ext+diag)
def X(row):return Counter({(c,v):x for (c,v),x in row.items() if c>=0 or (c==-1 and v==A)})
def delta(row,v):return 3*row[-2,v]-sum((1+v.count(c))*row[-1,word(*v,c)] for c in A)
def f(i,row):
    b,h=sel_pairs[i]
    r,=set(I)-{i,b,h}
    return delta(row,word(i,i,h,r))-delta(row,word(0,i,i,r))
def rank(rows):
    # Sparse elimination over Q, without modular reduction.
    piv={}
    for source in rows:
        rr=clean(source)
        while rr:
            a=min(rr)
            x=rr[a]
            if a not in piv:
                piv[a]={k:Q(v)/x for k,v in rr.items()}
                break
            for t,y in piv[a].items():
                rr[t]-=x*y
                if not rr[t]:del rr[t]
    return len(piv)
assert all(not X(C[ab]) and not any(f(i,C[ab]) for i in I) for ab in pure)
assert rank(C[ab] for ab in pure)==156
for i in I:
    row=C[Z[i]]
    assert row[-1,Yih(i,0)]==6
    for j,(b,h) in sel_pairs.items():
        r,=set(I)-{j,b,h}
        assert row[-2,word(j,j,h,r)]==row[-2,word(0,j,j,r)]==0
        for y in sup(row,-1)-{A,Yih(i,sel_pairs[i][1])}:
            assert f(j,Counter({(-1,y):1}))==-int(i==j and y==Yih(i,0))
        assert not C[75,-1][-1,Yih(j,0)]
        if i!=j:assert row[-1,Yih(j,0)]==C[Zp[i]][-1,Yih(j,0)]==0
    assert not X(combine((56,row),(41,C[Zp[i]]),(-Q(224,3),C[75,-1])))
top=[C[22,4],C[75,-1]]+[combine((Q(3,4),C[75,i]),(Q(9,8),C[132+2*i,-1])) for i in I]
assert rank(map(X,top))==6
assert all(sup(C[ab],c)<=set(U.values())-{U[c]} for ab in ext for c in A)
assert all(sup(C[ab],0)=={U[0]} for ab in diag)
assert all(sup(C[ab],c)<=set(U.values()) for ab in diag for c in A)
assert rank([{c:C[ab][c,U[c]] for c in I} for ab in diag])==4
print('PASS exact ranks over Q: 923 constant pure rows of rank 156, X rank 6, diagonal rank 4; four T witnesses and kernel combinations')
R0={i:R(i,1+i%4) for i in I}
special=[*(M(i) for i in I),*R0.values()]
qbranches=[*(N(i) for i in I),*(P(i) for i in I)]
for group in [special,qbranches]:
    assert all(disjoint(C[a],C[b]) for a,b in choose(group,2))
assert all(disjoint(C[a],C[b]) for a in special for b in ext+diag)
assert all(v.count(0)<3 for a in special+[B(i) for i in I] for c,v in free(C[a]))
for i in I:
    assert all(free(C[R(i,j)])==free(C[R0[i]]) for j in I if i!=j)
    assert sup(C[R0[i]],i)=={U[i]} and not C[B(i)][0,U[i]] and not C[B(i)][0,U[0]]
    assert sup(C[B(i)],i)<=set(U.values())
    assert sup(C[M(i)],i)<={V(i,j) for j in I if j!=i}
    assert all(sup(C[B(i)],c)<=set(U.values())|{V(i,j) for j in I if j!=i} for c in A)
    for j in I:
        assert not C[M(j)][i,U[i]]
        if i==j:continue
        assert not C[B(i)][j,U[j]]
        assert sup(C[B(i)],i)&sup(C[M(j)],i)=={U[j]}
        assert all(not C[B(t)][j,V(i,j)] for t in I if t!=i)
for pu,qu in product(range(4),repeat=2):
    p,q=vertices[pu],vertices[qu]
    laws=atoms[:170]+[corners[k][qu if (k-170)%5 in (1,2) else pu] for k in range(170,190)]
    for i in I:
        M0,B0,N0,P0,R1=[branch(a,laws) for a in (M(i),B(i),N(i),P(i),R0[i])]
        assert al*mass(free(M0))==2+4*p[i-1]
        assert be*mass(free(R1))==2
        assert be*R1[0,U[i]]==Q(1,2) and be*B0[i,U[i]]==Q(3,2)
        assert all(free(branch(R(i,j),laws))==free(R1) for j in I if i!=j)
        for j in I:
            if j==i:continue
            assert al*M0[j,U[i]]==2 and al*M0[i,V(i,j)]==2*(p[i-1]+p[j-1])
            for c in I:
                if c!=i:assert be*B0[c,V(i,j)]==be*R1[c,V(i,j)]==2*(p[j-1]+int(j==c)*p[i-1])
            for c in set(I)-{i,j}:assert be*P0[i,T(j)]==al*N0[c,T(j)]==1-q[j-1]
print('PASS all special support exclusions and identities at 16 corners, including arbitrary R variants, Q residual bounds and detectable q coordinates')
# Enumerate samples including the last position, then derive joint skip, read and
# maximal history preparation by taking two successive coordinatewise minima.
@cache
def oracle(old):
    hist={c:Counter(word(*w) for w in choose((*old,c),5)) for c in A}
    sk=hist[0].copy()
    for c in I:sk &= hist[c]
    result=Counter({(-1,y):t for y,t in sk.items()})
    for c in A:
        for y,t in (hist[c]-sk).items():
            v=list(y);v.remove(c)
            result[c,tuple(v)]+=t
    oldparts={v for c,v in result if c>=0}
    benchmark=sum(min(result[c,v] for c in A) for v in oldparts)
    return result,benchmark
def d_center(w,b):
    if len(set(w))==5:
        j,=[a for a in A if w.count(a)==2]
        if j==0:return Q(68,3) if b==0 else Q(4)
        return Q(0) if b!=j else Q(32 if w[-1] in (0,j) else 16,3)
    t=w.count(0)
    if len(set(w))==4 and t>=2:
        i,=set(I)-set(w)
        return Q(t,3)*(Q(37,4) if b==0 else Q(9,2) if b==i else Q(5))
    return Q()
def scale(row,n):
    out={}
    for t,x in row.items():
        z=x*n
        assert z==int(z)
        out[t]=int(z)
    return out
den=math.lcm(*(x.denominator for r in C.values() for x in r.values()))
C0={ab:scale(joint(r),den) for ab,r in C.items()}
P0={ab:int(prep(r)*den) for ab,r in C.items()}
seen6=set()
tot=Q()
peak=Q()
patterns=Counter()
prefixes=0
for number,z in enumerate(Y):
    stop=prefix[0][number]
    target,optimal=oracle(z)
    assert scale(joint(stop),6)==target and prep(stop)*6==optimal
    ways=math.factorial(5)//math.prod(math.factorial(s) for s in Counter(z).values())
    for sixth in A:
        w=(*z,sixth)
        mu=Counter()
        for part in (l0[number]['next_skip'],l0[number]['next_read'][sixth]):
            for j,t in part.items():mu[int(j)]+=Q(t)
        assert sum(mu.values())==1
        seen6.update(mu)
        stop=combine(*((v,prefix[1][s]) for s,v in mu.items()))
        target,optimal=oracle(word(*w))
        assert scale(joint(stop),21)==target and prep(stop)*21==optimal
        g={i:mu[K[i]]/al for i in I}
        h={i:mu[K[i]+1]/be for i in I}
        if len(set(w))==5 and w.count(0)==2:
            assert set(g.values())=={Q(1,9)} and not any(h.values())
            patterns['doubled-zero']+=1
        elif len(set(w))==4 and w.count(0)>=2:
            i,=set(I)-set(w)
            assert g==h=={j:Q(w.count(0)*int(j==i),18) for j in I}
            patterns['one-missing']+=1
        else:
            assert not any(g.values()) and not any(h.values())
            patterns['none']+=1
        md=math.lcm(*(x.denominator for x in mu.values()))
        cents=scale(mu,md)
        for b in A:
            prefixes+=1
            resp=Counter()
            prepared=0
            for s,t in cents.items():
                for a in ((s,-1),(s,b)):
                    if a not in C0:continue
                    for y,x in C0[a].items():resp[y]+=x*t
                    prepared+=P0[a]*t
            target,optimal=oracle(word(*w,b))
            assert resp=={k:v*den*md for k,v in target.items()}
            d=6*(optimal-Q(prepared,den*md))
            assert d==d_center(w,b)
            peak=max(peak,d/336)
            tot+=ways*d/336
assert prefixes==3150 and seen6==set(range(179))
assert peak==Q(17,252) and tot/5**7==Q(48,15625)
print('PASS all 126+630+3150 ordered representatives at center, reachability, skip/read, preparation and weights', dict(patterns), 'mean',tot/5**7,'peak',peak)
# Independent integer check of the slope estimate. The balancing component in
# each fill permutation is obtained just by imposing zero total derivative.
def ideals():
    for mask in range(1,128,2):
        ss={a for a in range(8) if mask>>a&1}
        if all((t & ~(1<<j)) in ss for t in ss for j in range(3)):
            yield ss
assert len(list(ideals()))==18
shifts=set()
for ok in ideals():
    for a,b in product((-1,1),repeat=2):
        for x,y in product((0,-a),(0,-b)):
            lo=(0,a,b)
            up=(0,x,y)
            result=[0,0,0]
            for order in permutations(range(3)):
                mask=0
                vals=[0,0,0]
                slot=None
                for j in order:
                    if mask not in ok:vals[j]=lo[j]
                    elif mask|(1<<j) in ok:vals[j]=up[j]
                    else:slot=j
                    mask|=1<<j
                vals[slot]=-sum(vals)
                result=[r+v for r,v in zip(result,vals)]
            shifts.add(tuple(result))
assert len(shifts)==31
dp={1:6,2:-6,3:0,4:0}
largest=0
for s in shifts:
    def dx(i,j):
        other,=(({i,j}-{1}) if 1 in (i,j) else set(I)-{1,i,j})
        return dp[i]+dp[j]+s[other-2]
    for i,j,c,r in permutations(I,4):
        def midpoint2(c,r):
            lo=[0,dx(i,j)-2*dp[i],2*dp[j]-dx(j,r)]
            up=[dx(i,j),2*dp[j],-dx(i,c)]
            return [min(lo)+min(up),max(lo)+max(up)]
        # For a fixed derivative formula the bound is convex in the two
        # midpoint variables. Four corners cover the full rectangle.
        for u,v in product(midpoint2(c,r),midpoint2(r,c)):
            values=[0,2*dx(i,j),u,v]
            largest=max(largest,*(abs(4*z-sum(values)) for z in values))
assert largest==72
print('PASS 18 downward-closed families, 31 shift derivatives, midpoint rectangles, maximal scaled numerator',largest,'/ 12')
# Check the indicated two-point split, the four possible star counts, and
# the cheaper 191-width choice of minimizing free levels at first price 8.
def qualify(pp):
    l={j:min(p[j-1] for p in pp) for j in I}
    return {i for i in I if all(min(p[i-1]+p[j-1] for p in pp)+sum(l[t] for t in set(I)-{i,j})>=Q(1,4) for j in I if i!=j)}
def vec(*ints):return tuple(Q(x,sum(ints)) for x in ints)
pair=[vec(7,7,1,1),vec(1,1,7,7)]
assert qualify(pair)==set(I)
assert qualify([vec(0,0,1,1),vec(1,1,0,1),vec(1,1,1,0)])=={3,4}
assert qualify([vec(0,0,1,1),vec(0,1,0,1),vec(1,1,1,0)])=={4}
assert not qualify([letter(1),letter(2)])
for i,j in enumerate((2,1,4,3),1):
    H=Counter()
    for c in A:
        if c in (0,i):H[c,U[i]]=Q(1,2)
        elif c==j:
            for t in set(I)-{i}:H[c,V(i,t)]=Q(1,4) if t==j else Q(1,8)
        else:H[c,V(i,c)]=Q(1,2)
    assert mass(H)==Q(1,2)
    A0=combine((45,atoms[k(i)+3]),(-5,atoms[k(i)+4]))
    fixed=combine((1,A0),(1,H))
    assert mass(fixed)==Q(81,2) and min(fixed.values())>=0
    for p in pair:
        rem=combine((1,core(i,star(p),False)),(-1,H))
        assert mass(rem)==Q(9,2) and min(rem.values())>=0
def special_y(t):
    x={(1,2):Q(1,2)+t,(1,3):Q(1,2)+t,(1,4):Q(),(2,3):1-2*t,(2,4):Q(1,2),(3,4):Q(1,2)}
    p=t,(1-t)/2,(1-t)/2,Q()
    y=Counter({(i,c,j):Q() for i,j in permutations(I,2) for c in I})
    for c in I:
        for i in set(I)-{c}:y[i,c,c]=x[word(i,c)]
        if c!=4:
            y[4,c,2]=y[4,c,3]=Q(1,2)
    for i,j in ((2,3),(3,2)):
        y[i,1,j]=Q(1,2)-t
        y[1,i,j]=Q(1,2)-t
        y[j,i,1]=2*t
        y[1,4,i]=Q(1,2)
        y[i,4,1]=t
        y[i,4,j]=Q(1,2)-t
    assert min(y.values())>=0
    for i in I:
        assert sum(x[word(i,j)] for j in I if j!=i)==1+2*p[i-1]
        for c in I:
            assert sum(y[i,c,j] for j in I if j!=i)==int(i!=c)
            for j in I:
                if i!=j:assert y[i,c,j]+y[j,c,i]==x[word(i,j)]
    return y
ys=[special_y(t) for t in (Q(),Q(1,2))]
assert {i for i in I if all(ys[0][i,c,j]==ys[1][i,c,j] for j in set(I)-{i} for c in I)}=={4}
assert {i for i in I if all(sum(min(y[i,c,j] for y in ys) for j in set(I)-{i})>=Q(1,4) for c in set(I)-{i})}=={1,4}
print('PASS special split masses and signs, star counts 4,2,1,0 and nonunique optimal level counts at free first price 8')
