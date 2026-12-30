"""Independent, exact verification of the base table and two perturbations.
Run from unrestricted with nice -n 15 python3 -IBS ref-closed/check.py.
Uses JSON only; no project modules or checkers. All histogram keys are sorted.
"""
import gzip, json, hashlib, math, sys, os, time
from pathlib import Path
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations as choose, combinations_with_replacement as multisets, product
from functools import lru_cache

assert __debug__
started = time.process_time()
root = Path(__file__).resolve().parents[1]
src = root / 'confined188/cap.json.gz'
reference = root / '../exact/data/machine179.json'
print('Python',sys.version.replace('\n',' '),os.uname().sysname,os.uname().machine,'nice',os.nice(0))
for f in [src,reference,root/'width.tex',root/'stop-seven/draft-mass.tex',root/'stop-seven/CLOSED.ru.md',root/'stop-seven/SMOOTH.ru.md',Path(__file__)]:
    print('sha256',hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
base, coeff = json.loads(gzip.decompress(src.read_bytes()))
L = base['layers']
assert base['k']==5 and [len(a) for a in L]==[126,179,188]
assert L[0]==json.loads(reference.read_bytes())['layers'][0]
print('machine179 six-letter memory transition including decoder matches exactly')
A=range(5)
I=range(1,5)
H=[''.join(t) for t in multisets('01234',5)]
H4=[''.join(t) for t in multisets('01234',4)]
def add(v,c): return ''.join(sorted(v+str(c)))
def old(y,c):
    assert str(c) in y
    return y.replace(str(c),'',1)
def integer(r):
    assert r.denominator==1
    return r.numerator

# Store sparse rows with a single integral scale for each layer.
def rowden(rows):
    return math.lcm(*(F(z).denominator for a in rows for b in a.values()
                      for d in (b if type(b) is list else [b]) for z in d.values()))
J,K,D=map(rowden,L)
D=math.lcm(D,*(F(v).denominator for a in coeff for v in a[4:]))
def scale(row,den,prefix=''):
    entries=[row[prefix+'skip']]+row[prefix+'read']
    assert len(entries)==6
    out={c-1:{(int(k) if prefix else H[int(k)]):integer(F(v)*den)
               for k,v in a.items()} for c,a in enumerate(entries)}
    assert all(v>=0 for r in out.values() for v in r.values())
    assert all(sum(out[c].values())+sum(out[-1].values())==den for c in A)
    if not prefix: assert all(str(c) in y for c in A for y in out[c])
    return out
S6,S7,S8=([scale(x,den) for x in rows] for rows,den in zip(L,(J,K,D)))
N6,N7=([scale(x,den,'next_') for x in rows] for rows,den in zip(L,(J,K)))
for resp,nextlaw in [(S6,N6),(S7,N7)]:
    assert all(sum(s[-1].values())==sum(t[-1].values()) for s,t in zip(resp,nextlaw))
def blend(probs,rows,c):
    out=defaultdict(int)
    for i,w in probs.items():
        for k,v in rows[i][c].items(): out[k]+=w*v
    return {k:v for k,v in out.items() if v}
def step(probs,rows,c):
    return dict(Counter(blend(probs,rows,-1))+Counter(blend(probs,rows,c)))
def prep(r):
    byold=[{old(y,c):w for y,w in r[c].items()} for c in A]
    return {v:min(a[v] for a in byold) for v in set.intersection(*(set(a) for a in byold))}
def prep_total(r): return sum(prep(r).values())
@lru_cache(None)
def target(w):
    # All masses in units 1/336. Maximal skip as the coordinatewise
    # common submeasure and maximal preparation from residual reads.
    unit=integer(F(336,math.comb(len(w)+1,5)))
    answers=[Counter(''.join(v) for v in choose(add(w,c),5)) for c in A]
    common=answers[0].copy()
    for a in answers[1:]: common &= a
    read={c:{y:n*unit for y,n in (answers[c]-common).items()} for c in A}
    r={-1:{y:n*unit for y,n in common.items()},**read}
    return r,prep_total(r)
def test_stop(w,probs,rows,scaleall):
    r,possible=target(''.join(sorted(w)))
    for c in range(-1,5):
        actual=blend(probs,rows,c)
        assert {k:v*336 for k,v in actual.items()}=={k:v*scaleall for k,v in r[c].items()},(w,c)
    return possible
# All corners and affine extensions. We store a centred eight-vector.
zero=(0,)*8
coef=[defaultdict(dict) for _ in S8]
for layer,l,c,y,*a in coeff:
    assert layer==1 and H[y] in S8[l][c] and H[y] not in coef[l][c]
    v=tuple(integer(F(e)*D) for e in a)
    assert len(v)==8 and sum(v[:4])==sum(v[4:])==0
    coef[l][c][H[y]]=v
def get(l,c,y): return coef[l][c].get(y,zero)
def delta(v,i,j): return v[i]+v[4+j]
corners=list(product(range(4),repeat=2))
def corner(l,i,j):
    return {c:{y:b+delta(get(l,c,y),i,j) for y,b in r.items()} for c,r in S8[l].items()}
def column_sums(vectors): return tuple(sum(t) for t in zip(zero,*vectors))
def slopes(l,c,i,j):
    d={}
    for y in set(coef[l][c])|set(coef[l][-1]):
        a,b=get(l,c,y),get(l,-1,y)
        d[y]=a[j]-a[i]+b[j]-b[i]
    assert sum(d.values())==0
    return {y:F(t,D) for y,t in d.items() if t}
def tv(d): return sum(map(abs,d.values()),F(0))/2
def rate(l,k):
    return max((tv(slopes(l,c,i,j)),c,i-k+1,j-k+1)
               for c in A for i,j in choose(range(k,k+4),2))
Pall={}; Qall={}; Prep=[]; PrepChange=[]; Observed=[]; mins={}
for l,r in enumerate(S8):
    cr=[corner(l,i,j) for i,j in corners]
    for rc in cr:
        assert all(w>=0 for a in rc.values() for w in a.values())
        assert all(sum(rc[c].values())+sum(rc[-1].values())==D for c in A)
        for y in rc[-1]:
            assert min(rc[c].get(y,0) for c in A)==0
    for c in r:
        for y in r[c]: mins[l,c,y]=F(min(x[c][y] for x in cr),D)
    vm=set(old(y,c) for c in A for y in r[c])
    prepvec=[]
    for v in vm:
        m=[c for c in A if all(rc[c].get(add(v,c),0)==min(rc[d].get(add(v,d),0) for d in A) for rc in cr)]
        assert m,(l,v)
        prepvec.append(get(l,m[0],add(v,m[0])))
    Prep.append(prep_total(r))
    PrepChange.append(column_sums(prepvec))
    for (i,j),rc in zip(corners,cr):
        assert prep_total(rc)==Prep[-1]+delta(PrepChange[-1],i,j)
    p,q=rate(l,0),rate(l,4)
    if p[0]: Pall[l]=p[0]
    if q[0]: Qall[l]=q[0]
    assert p[0]+q[0]<=F(1,7)
    if p[0] or q[0]:
        print('label',l,'Lp',str(p[0]),'at',p[1:],'Lq',str(q[0]),'at',q[1:])
assert len(Pall)==14 and len(Qall)==8 and set(Pall)&set(Qall)=={168}
assert max(Pall.values())==F(1,7) and max(Qall.values())==F(9,212)
assert Pall[168]==F(7,270) and Qall[168]==F(1,60)
assert any(slopes(168,c,0,2) for c in A)
print('unchanged e1 -> e3 witness at 168',next((c,{k:str(a) for k,a in slopes(168,c,0,2).items()}) for c in A if slopes(168,c,0,2)))
assert slopes(177,2,4,6)=={'00012':F(2,108),'00022':F(-3,108),'00024':F(1,108)}
print('177 c2 q1->q3 on 00012,00022,00024 = (2,-3,1)/108')

# Build X and Y from the claimed four k_i vectors, independently of other software.
E={i:167+5*(i-1) for i in I}
Krow={1:44,2:33,3:26,4:20}
M={1:F(53,3),2:F(27),3:F(27),4:F(27)}
W={i:{E[i]:1/M[i],E[i]+1:F(-1,45)} for i in I}
assert set(Qall)==set().union(*(set(d) for d in W.values()))
for i in I:
    for off in (0,1):
        col=E[i]+off
        got=[(a,c,F(row[c][col],K)) for a,row in enumerate(N7) for c in row if row[c].get(col)]
        t=(M[i] if not off else F(45))/56/(F(123,112) if not off else F(69,56))
        assert got==[(Krow[i]+off,0,t)],(i,got,t)
        print('incoming',col,got[0][:2],str(t))
X={};Y={}
for i in I:
    for l,k in W[i].items():
        if i in (3,4):
            x=27*k*(1 if i==3 else -1)
            X[l]={'0001':x,'0002':-x}
            assert Qall[l]<=F(1,36) and l not in Pall
        y=k*(1 if i in (1,2) else -1)
        v,skip=('0003','00023') if i in (1,4) else ('0004','00014')
        Y[l]={v:y,skip:-y}
def observed(v,c):
    x=defaultdict(F)
    for k,w in v.items(): x[add(k,c) if len(k)==4 else k]+=w
    return {k:w for k,w in x.items() if w}
assert observed(X[177],2)=={'00012':1,'00022':-1}
mread=[];mskip=[]
for l,dy in Y.items():
    dx=X.get(l,{})
    assert sum(dx.values())==sum(dy.values())==0
    assert not(set(dx)&set(dy))
    for v,z in {**dx,**dy}.items():
        if len(v)==4:
            mread.extend(mins[l,c,add(v,c)] for c in A)
            assert mins[l,0,add(v,0)]>=abs(z)/100
        else:
            mskip.append(mins[l,-1,v])
            assert mins[l,-1,v]>=abs(z)/100
    assert all(tv(observed(dx,c))<=1 and tv(observed(dy,c))<=F(3,53) for c in A)
    assert observed(dy,0) and set(observed(dy,0)).isdisjoint(observed(dx,0))
    assert not dx or observed(dx,0)
    print('directions',l,'Xc0', {a:str(b) for a,b in observed(dx,0).items()},'Yc0',{a:str(b) for a,b in observed(dy,0).items()})
assert min(mread)>=F(1,18) and min(mskip)>=F(4,135)
print('read min',str(min(mread)),'skip min',str(min(mskip)))
print('All 16 corners x 188 labels normalized, nonnegative, common minimizing input for each old part')

# Variant for finite-information lower bounds with known polynomial degree.
R={l:{'0003':u,'0004':-u} for i in [1,2] for l,k in W[i].items()
   for u in [(1 if i==1 else -1)*k]}
assert set(R).isdisjoint(X)
for l,d in R.items():
    least=min(mins[l,c,add(v,c)] for v in d for c in A)
    assert least>=F(1,18) and max(map(abs,d.values()))<=F(3,53)
    print('R',l,'min',str(least),'c=0',{a:str(b) for a,b in observed(d,0).items()})
    assert all(tv(observed(d,c))==abs(d['0003']) for c in A)
print('Independent X and R, disjoint supports.')
for l in sorted(Qall):
    y='00004' if l in (177,178) else '00003'
    assert y not in observed(X.get(l,{}),0)
    v=slopes(l,0,4,6)[y]
    assert v
    print('q1 -> q3 c=0 marker',l,y,str(v))
# Verify every history. Earlier stopping distributions, reads, preparation,
# final law and complete deficit profile, including the fixed entries of width.tex.
def expected(w,b,p,q):
    # Inputs p,q are one-based vertex numbers.
    if len(set(w))==5:
        j=next(int(a) for a,v in Counter(w).items() if v==2)
        if j==0: return F(68,3) if b==0 else F(4)
        if b!=j: return F(0)
        return F(32 if int(w[-1]) in (0,j) else 16,3)
    t=w.count('0')
    if len(set(w))==4 and t in (2,3):
        i=next(i for i in I if str(i) not in w)
        return F(t,3)*((8+(q==i) if b==0 else F(7,2) if b==i else F(4))+4*(p==i))
    return F(0)
def verify_zero_changes(probs):
    # Linear coefficients of the complete final raw branch measures.
    all_changes=defaultdict(list)
    for l,w in probs.items():
        for c,d in coef[l].items():
            for y,v in d.items():
                all_changes[c,y].append(tuple(t*w for t in v))
    for a in all_changes.values(): assert column_sums(a)==zero
def dot(probs,v):
    return sum((probs.get(l,0)*z for l,z in v.items()),F(0))
def test_direction(probs,direction):
    offset=defaultdict(F)
    for l,v in direction.items():
        if l not in probs: continue
        for key,z in v.items(): offset[key]+=probs[l]*z
    assert all(x==0 for x in offset.values())
P6=list(map(prep_total,S6));P7=list(map(prep_total,S7))
covered6=set();covered7=set();n=0;knz=Counter();means=Counter();peak=Counter();profiles=Counter()
for index,a in enumerate(H):
    multiplicity=120//math.prod(math.factorial(k) for k in Counter(a).values())
    assert test_stop(a,{index:1},S6,J)*J==336*P6[index]
    for b6 in A:
        w=a+str(b6)
        mu=step({index:1},N6,b6)
        assert sum(mu.values())==J
        covered6.update(mu)
        assert test_stop(w,mu,S7,J*K)*J*K==336*sum(m*P7[k] for k,m in mu.items())
        for b in A:
            probs=step(mu,N7,b)
            assert sum(probs.values())==J*K
            covered7.update(probs)
            n+=1
            contractions={dot(probs,k)/(J*K) for k in W.values()}
            assert len(contractions)==1
            knz[contractions.pop()]+=1
            test_direction(probs,X); test_direction(probs,Y); test_direction(probs,R)
            old_max=test_stop(w+str(b),probs,S8,J*K*D)
            verify_zero_changes(probs)
            prepared=sum(m*Prep[l] for l,m in probs.items())
            dv=column_sums([tuple(m*t for t in PrepChange[l]) for l,m in probs.items()])
            for i,j in corners:
                true=old_max-F(336*(prepared+delta(dv,i,j)),J*K*D)
                theory=expected(w,b,i+1,j+1)
                assert true==theory,(w,b,i,j,true,theory)
                means[i,j]+=multiplicity*true
                peak[i,j]=max(peak[i,j],true)
            profiles[multiplicity]+=1
assert n==3150 and len(covered6)==179 and len(covered7)==188
assert sum(m*t for m,t in profiles.items())==5**7
assert all(means[v]/(336*5**7)==F(48,15625) and peak[v]/336==F(17,252) for v in corners)
print('3150 exact histories, 78125 by multiplicity, k_i products', {str(k):w for k,w in knz.items()})
print('Base stopping laws, reads, all affine coefficients, earlier preparation, full final profile and X,Y,R: PASS')
print('mean 48/15625, peak 17/252 at all 16 corners, reachable states 179/188')
print('CPU seconds',round(time.process_time()-started,3))
