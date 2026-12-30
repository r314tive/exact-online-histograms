"""Finite premises for the width-189 floor. Use python3 -IBS lower.py.
Only the original bare LP builder and the exposed-face dual are shared with the
project. This file owns the elimination, projections, and response checks.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import combinations as choose, permutations as ordered, combinations_with_replacement as cwr
from math import gcd,lcm
from hashlib import sha256
import os, platform, sys, runpy, json
assert __debug__
print('native', platform.platform(), sys.version, 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
point = Path(__file__).resolve().parents[2]
for name in ['constrained/face_check.py','constrained/relax_bare.py','constrained/symmetric.py',
             'constrained/mean-face.json','exact/data/machine179.json']:
    print(name,sha256((point/name).read_bytes()).hexdigest())
lp,costs,keep=runpy.run_path(str(point/'constrained'/'face_check.py'))['exposed'](True)
# Multiply each sparse equality by one common denominator and solve with a
# triangular integer pivot system. Back substitution gives independent
# coordinate vectors in the free variables and the affine constant (-1).
def primitive(w):
    g=gcd(*w.values())
    if g>1:
        return {k:x//g for k,x in w.items()}
    return w
def integer(w):
    d=lcm(*(x.denominator for x in w.values()))
    return primitive({k:int(d*x) for k,x in w.items() if x})
rr=[]
for (lo,hi),r in zip(lp.bounds,lp.rows,strict=True):
    if lo==hi:
        z={k:v for k,v in r.items() if k in keep}
        z[-1]=-lo
        rr.append(integer(z))
assert len(rr)==57799
I=set(range(1,5)); A=I|{0}
Y=list(cwr(range(5),5))
def word(*letters):return tuple(sorted(letters))
K=dict(zip(sorted(I),(44,33,26,20)))
W=dict(zip(sorted(I),(153,113,110,108)))
N=lambda i:(K[i],0)
M=lambda i:(K[i],-1)
H=lambda i:(K[i]+1,-1)
R=lambda i,j:(K[i]+1,j)
Qi=lambda i:R(i,i)
Ps=lambda i:R(i,0)
U=lambda i:word(*(A-{i}))
E=lambda i,j:word(0,0,*(I-{i,j}))
T=lambda j:word(0,0,0,j)
G=lambda i:word(0,*U(i))
L=lambda i,j:word(0,i,i,j)
Vstar=lambda i:{E(i,j) for j in I-{i}}
shared=set.union(*(Vstar(i) for i in I))

# The bare LP fixes the total seventh skip at a past, not the distribution
# of skip outputs by state. The latter is forced by the complete stop law.
data=json.loads((point/'exact/data/machine179.json').read_text())['layers'][0]
mu={}
allowed=defaultdict(lambda:set(Y))
for y,row in zip(Y,data,strict=True):
    for c in A:
        past=y+(c,)
        r=Counter()
        for branch in [row['next_skip'],row['next_read'][c]]:
            for s,x in branch.items():r[int(s)]+=Q(x)
        assert sum(r.values())==1 and min(r.values())>0
        mu[past]=r
        for b in A:
            possible=set(choose(word(*past,b),5))
            for s in r:allowed[s].intersection_update(possible)
def history(w):return mu[word(*map(int,w[:5]))+(int(w[-1]),)]
m=history('012340')
for i in I:
    assert allowed[K[i]]=={G(i)}
    assert {s for s in m if G(i) in allowed[s]}=={K[i]}
    x=min(Counter(choose(word(0,1,2,3,4,0,b),5))[G(i)] for b in A)
    assert x==1 and 56*x/(21*m[K[i]])==Q(896,41)
    rr.append({lp.var.index(('k',K[i])):41,-1:-896})
special={s for i in I for s in (K[i],K[i]+1)}
free=[r for r in mu.values() if not r.keys()&K.values()]
assert len(free)==561 and set.union(*(set(r) for r in free))==set(range(179))-special
pos=['002344','001344','001244','001233']
signed=Counter()
for i,w in enumerate(pos,1):
    r=history(w)
    assert {s:672*r[s] for s in r.keys()&special}=={K[i]:82,K[i]+1:92}
    signed.update(r)
signed.update(history('012344'))
signed.subtract(history('001234'))
assert min(signed.values())>=0 and all(signed[K[i]]==0 and 672*signed[K[i]+1]==92 for i in I)
print('PASS all 630 representatives for seventh skip, 4 forced k, 561 histories covering 171, six signed histories and all transfer words')
freq=Counter(k for row in rr for k in row if k>=0)
piv={}
number={}
for row in sorted(rr,key=lambda v:(len(v),sum(map(abs,v.values())))):
    w=row.copy()
    while w:
        j=min((k for k in w if k in piv),key=number.get,default=None)
        if j is None:
            j=min((k for k in w if k>=0),key=lambda x:(freq[x],-x))
            number[j]=len(piv)
            piv[j]=w
            break
        z=piv[j]
        b,a=z[j],w[j]
        w=primitive({k:v for k in w.keys()|z.keys() if (v:=b*w.get(k,0)-a*z.get(k,0))})
assert len(piv)==9027, len(piv)
class Vect(dict):
    def __add__(self,w):
        w=asvec(w)
        return Vect({k:v for k in self.keys()|w.keys() if (v:=self.get(k,0)+w.get(k,0))})
    __radd__=__add__
    def __mul__(self,r):
        return Vect({k:r*v for k,v in self.items()}) if r else Vect()
    __rmul__=__mul__
    def __sub__(self,w):return self+asvec(w)*-1
    def __rsub__(self,w):return self*-1+w
def asvec(w):return w if isinstance(w,Vect) else Vect({-1:w} if w else {})
vec={k:Vect({k:1}) for k in (keep|{-1})-piv.keys()}
for i in reversed(piv):
    vec[i]=sum((vec[k]*Q(-a,piv[i][i]) for k,a in piv[i].items() if k!=i),Vect())
for w in rr:
    assert not sum((vec[k]*a for k,a in w.items()),Vect())
print('PASS independent elimination', len(rr),'equations',len(piv),'pivots',len(keep)-len(piv),'free variables',flush=True)
tags=defaultdict(set)
forms=defaultdict(Vect)
mult={}
for i in I:
    mult[K[i]]=Q(123,112)
    mult[K[i]+1]=Q(69,56)
    mult[K[i]+2]=Q(45,112)
    mult[W[i]]=Q(15,112)
for k in keep:
    if len(lp.var[k])!=4 or not vec[k]: continue
    s,b,c,v=lp.var[k]
    if c!=-2:
        t=list(Y[v])
        if c>=0:t.remove(c)
        v=tuple(t)
    tags[s,b].add((c,v))
    forms[(s,b),c,v]=vec[k]*mult.get(s,1)
def sup(z,c):return {v for x,v in tags[z] if x==c}
def P(z,v):return forms[z,-2,v]
def S(z,y):return forms[z,-1,y]
def F(z,c,v):return forms[z,c,v]
def proj(z,v):return 3*P(z,v)-sum((1+v.count(c))*S(z,word(*v,c)) for c in A)
def coeff(s):return vec[lp.var.index(('k',s))]*mult.get(s,1)
def deficit(i,b):
    v=word(0,0,0,*(I-{i}))
    found=[best-sum((vec[k]*x for k,x in row.items() if k in vec),Vect())
           for (w,letter),(best,row,n) in costs.items() if word(*w)==v and b==letter]
    assert found and all(x==found[0] for x in found)
    return found[0]
p={i:(deficit(i,i)-Q(7,2))*Q(1,4) for i in I}
q={i:deficit(i,0)-8-4*p[i] for i in I}
assert sum(p.values())==sum(q.values())==asvec(1)
special={s for i in I for s in (K[i],K[i]+1)}
Tset={T(j) for j in I}
for z in list(tags):
    for c in A:
        if sup(z,c)&shared:assert z[0] in special and not(z[0] in K.values() and z[1]>0)
        if sup(z,c)&Tset:assert z in {f(i) for f in (N,Ps) for i in I}
assert all(any(not(sup(z,c)&sup(w,c)) for c in A)
           for z,w in choose([f(i) for i in I for f in (N,Ps)],2))
assert all(any(not(sup(z,c)&sup(w,c)) for c in A)
           for z,w in choose([M(i) for i in I]+[R(i,j) for i,j in ordered(I,2)],2) if z[0]!=w[0])
Uq=lambda i:P(Qi(i),U(i))
u=lambda i,j:P(Qi(i),E(i,j))
hp=lambda i,j:P(H(i),E(i,j))
x2=lambda i,j:F(M(i),i,E(i,j))
CM=lambda i,j:P(M(i),E(i,j))
Z0=lambda i:(K[i]+2,0)
for i in I:
    J=I-{i}
    assert coeff(K[i])==asvec(24)
    assert tags[H(i)]=={(-1,G(i))}|{(-2,v) for v in Vstar(i)|{U(i)}}
    assert sup(M(i),i)==Vstar(i)
    assert sup(N(i),i)=={U(i)}
    assert sup(Ps(i),i)<=Tset
    assert sup(N(i),-2)&shared==sup(Ps(i),-2)&shared==Vstar(i)
    assert not any(sup(Z0(i),c) for c in A)
    assert sup(Ps(i),0)&shared==set()
    assert sup(Qi(i),i)&shared==set()
    assert set.intersection(*(sup(R(i,j),-1) for j in J))=={G(i)}
    assert set.intersection(*(sup(R(i,j),-2) for j in J))==Vstar(i)|{U(i)}
    assert F(Qi(i),i,U(i))==asvec(Q(3,2))
    assert sum(x2(i,j) for j in J)==2+4*p[i]
    assert sum(CM(i,j) for j in J)==13-4*p[i]
    assert sum(hp(i,j)+u(i,j) for j in J)==coeff(K[i]+1)-12
    assert sum(u(i,j) for j in J)+S(Qi(i),G(i))+Uq(i)==asvec(3)
    assert S(Qi(i),G(i))+S(H(i),G(i))==asvec(9)
    assert S(N(i),G(i))+S(Z0(i),G(i))==asvec(9)
    assert Uq(i)+P(H(i),U(i))==asvec(6)
    assert P(N(i),U(i))==8+P(H(i),U(i))+P(Ps(i),U(i))-P((W[i],0),U(i))
    assert sum(forms[(W[i],0),c,v] for c,v in tags[W[i],0] if c in [-1,-2])==asvec(Q(15,2))
    for j in J:
        v=E(i,j)
        assert P(R(i,j),v)==u(i,j)
        assert hp(i,j)+u(i,j)==CM(j,i)
        assert CM(i,j)+CM(j,i)+x2(i,j)==asvec(9)
        assert P(N(i),v)+P(N(j),v)+P(Z0(i),v)+P(Z0(j),v)+x2(i,j)==asvec(9)
        assert x2(i,j)==x2(j,i)==F(N(i),j,v)==F(Qi(i),j,v)
        assert F(Ps(i),i,T(j))==1-q[j]
        assert F(N(i),j,T(j))==1-q[i]-q[j]
        assert not F(N(i),i,T(j))
        assert not S(N(i),word(*T(i),j)) and not S(N(i),word(*T(j),j))
        assert all(F(N(i),k,T(j))==1-q[j] for k in J-{j})
        assert {k for k in I if v in sup(Qi(k),j)}=={i}
        assert {k for k in I if v in sup(M(k),j)}=={j}
        assert {k for k in I if v in sup(N(k),j)}=={i}
        assert {k for k in I for l in I-{k} if v in sup(R(k,l),j)}=={i}
        for t in J:
            assert sup(R(i,t),-2)&shared==Vstar(i)
            assert sup(R(i,t),i)=={U(i)}
            assert F(R(i,t),i,U(i))==asvec(2)
            assert sup(R(i,t),j)<=Vstar(i)
            assert sum(F(R(i,t),j,E(i,m)) for m in J)==asvec(2)
            for c in I:
                assert F(M(i),c,v)+F(M(j),c,v)==x2(i,j)
                assert F(R(i,t),c,v)==F(N(i),c,v)==F(M(j),c,v)
        assert word(*E(i,j),j)==G(i) and word(*E(i,j),i)!=G(i)
        pair={word(*E(i,t),j) for t in J-{j}}
        assert len(pair)==2 and G(i) not in pair and word(*U(i),j) not in pair
    for v in shared:
        assert sum(P((K[j],i),v) for j in I)==asvec(9*(i in v))
assert sum(S(N(i),G(i))+P(N(i),U(i))+sum(P(N(i),v) for v in Vstar(i)) for i in I)==asvec(50)
print('PASS incidence, support, 14-label premises, edge, column and row transfers, observed events, 50-unit budget',flush=True)
# D_i functional. Every S,P coeff must cancel label-by-label. F terms then
# combine to 3 on N_i by the previous residual identities.
for i in I:
    d=Counter()
    for j,k,l in ordered(I-{i}):
        rows=[(j,k,i,[(i,j),(k,l)],1),(i,j,k,[(j,k),(k,l)],1),(j,i,k,[(k,k),(j,l)],2)]
        for x,y,c,m,w in rows:
            for a,b in m:
                outcome=word(*T(a),b)
                for t,sgn in [(x,1),(y,-1)]:
                    if outcome in sup(N(i),-1): d[t,-1,outcome]+=sgn*w
                    if c in (a,b):
                        old=T(a if c==b else b)
                        for r in (-2,c):
                            if old in sup(N(i),r):d[t,r,old]+=sgn*w
    assert all(r>=0 for (t,r,v),g in d.items() if g)
    actual=0
    for (t,r,v),g in d.items():
        if not g:continue
        j=v[-1]
        assert j!=i and r!=i and v==T(j)
        actual+=g*(1-(t==j)-(t==i and r==j))
    assert actual==18
print('PASS all four D_i functionals: pure coefficients cancel and scaled N_i gives 3')
for i,j in ordered(I,2):
    rest=I-{i,j}
    z,w=(K[i]+2,j),(W[i],j)
    s=word(*U(i),j)
    assert tags[z]==tags[w]=={(-1,s),(-2,U(i))}|{(-2,L(j,x)) for x in rest}
    assert P(z,U(i))+P((K[i],j),U(i))==asvec(18)
    assert sum(forms[z,c,v] for c,v in tags[z])==asvec(Q(45,2))
    assert S(z,s)-S(w,s)==9-S(R(i,j),s)
    assert P(R(i,j),U(i))==Uq(i)-2-S(R(i,j),s)+sum(P(z,L(j,x))-P(w,L(j,x)) for x in rest)
print('PASS all 12 slack identities')
for d in I:
    trans=str.maketrans('4'+str(d),str(d)+'4')
    z=Counter()
    for w in pos+['012344']:z.update(history(w.translate(trans)))
    z.subtract(history('001234'.translate(trans)))
    assert min(z.values())>=0 and all(z[K[i]]==0 and 672*z[K[i]+1]==92 for i in I)
    for y,v in choose(Vstar(d),2):
        inc={(s,b) for s in +z for b in (-1,0) if {y,v}<=sup((s,b),-2) and any(sup((s,b),c)for c in A)}
        assert inc=={Ps(d)}
    assert sup(Z0(d),-2)&shared==Vstar(d)
    for i in I:
        assert not any(sup((K[i],d),c)&(shared|Tset) for c in A)
    assert not any(sup(Ps(d),i)&shared for i in A)
    for j in I-{d}:
        assert hp(d,j)+u(d,j)+hp(j,d)+u(j,d)+x2(d,j)==asvec(9)
        assert not S(N(d),word(*E(d,j),d))
    for j,k,h in ordered(I-{d}):
        vi=word(*E(d,j),k)
        vl=word(*E(d,h),k)
        assert len({vi,vl,word(*U(d),k),G(d)})==4
        assert not S(N(d),vi)
        assert x2(d,k)-x2(j,h)==2*(p[d]+p[k]-p[j]-p[h])
    assert sum(hp(i,d)+u(i,d) for i in I-{d})==13-4*p[d]
for b in range(5):
    for B in choose(sorted(I),b):
        tally=8-b
        for j in I:
            cnt=len(set(B)-{j})
            tally+=cnt+(cnt<3)
        assert tally==[12,14,16,17,16][b]
print('PASS all permuted signed histories, 12 special intersections, 16 cover counts, 24 ordered star events')
# Check the algebraic certificate in freely varying coordinates.
def name(*x):return Vect({x:1})
for i in I:
    J=I-{i}
    w=name('w',i)
    u=lambda h:name('u',i,h)
    z=lambda j,h:name('z',i,j,h)
    Z=lambda h:sum(z(j,h)for j in J)
    s=lambda h:w-2-u(h)-Z(h)
    A0=1-Z(i)-u(i)
    D=sum(z(j,j)for j in J)
    U=sum(u(j)for j in J)
    C=sum(9-s(j) for j in J)
    S1=sum(2+z(j,j)-z(j,i)for j,k in ordered(J,2))
    S2=sum(2+s(i)-s(j)+z(k,i)-z(k,j)for j,k in ordered(J,2))
    assert S1==2*(5+A0+D+u(i))
    assert S1+S2==3*(w-5+2*A0+D)+C+U
    assert 5*S1+2*S2==6*(w+3*A0+2*D+u(i))+2*(C+U)
    # Eliminate reverse directions of each triangle edge by substitution.
    def v(j,k,r):
        b=name('b',*sorted((j,k)))
        if j<k:return name('v',j,k,r)
        return b+2*(r not in (j,k))-name('v',k,j,r)
    def h(j,r):return name('c',j)-sum(v(j,k,r)for k in J-{j})
    def drop(j,k):return 2+h(j,j)-h(j,k)
    b=sum(name('b',*sorted((j,k)))for j,k in choose(J,2))
    Q0=sum(v(j,k,k)for j,k in ordered(J,2))
    assert sum(name('c',j)-h(j,i) for j in J)==6+b
    for j,k,l in ordered(J):
        assert drop(j,k)+drop(l,k)==6-b+Q0
print('PASS four free-vector slack certificates and 24 triangle identities')
print('NOT RUN proof of the strict190 rank theorem. No other rank input used here.')
# Any extra contributor with two moving V_r preparations used at
# a seventh zero on one of these histories is pure for every profile.
for i in I:
    a,b,c=sorted(I-{i})
    h='0'+str(a)*2+str(b)*2+str(c)
    row=history(h)
    assert not row.keys()&special and row[K[i]+2]==Q(40,672)
    possible=[(s,t)for s in row for t in (0,-1)if len(sup((s,t),-2)&Vstar(i))>=2]
    assert Z0(i) in possible
    assert all(not sup(z,k) for z in possible for k in A)
    print('PASS purity at d Lp=5/3',i,h,'compatible branches',len(possible))
assert {s:672*m for s,m in history('001234').items()if s in special}=={s:82 for s in K.values()}
assert sum(sum(hp(i,j)+forms[Qi(i),-2,E(i,j)]for j in I-{i}) for i in I)==asvec(48)
print('PASS seventh-letter transfer and total G=48')
