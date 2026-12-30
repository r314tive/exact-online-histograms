"""Small independent projected equations from the six-letter law. No LP, no upper table."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, combinations_with_replacement, permutations
from hashlib import sha256
from pathlib import Path
import json, os, platform, sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
base=Path(__file__).resolve().parents[2]
src=(base/'exact/data/machine179.json').read_bytes()
assert sha256(src).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
rows=json.loads(src)['layers'][0]
A=tuple(range(5))
I=A[1:]
K=dict(zip(I,(44,33,26,20),strict=True))
t=dict(zip(I,(153,113,110,108),strict=True))
alpha,beta,gamma,omega=(F(v,112) for v in (123,138,45,15))
unit=(-1,-1)
def sort(z): return tuple(sorted(z))
def U(i): return tuple(x for x in A if x!=i)
def W(i): return (0,)+U(i)
def V(i,j): return (0,0)+tuple(x for x in I if x not in (i,j))
hist={}
past=defaultdict(list)
for row,old in zip(rows,combinations_with_replacement(A,5),strict=True):
 for c in A:
    mu=Counter()
    for law in (row['next_skip'],row['next_read'][c]):
       for k,x in law.items():
          assert F(x)>0
          mu[int(k)]+=F(x)
    w=old+(c,)
    assert sum(mu.values())==1
    hist[w]=mu
    for s in mu:past[s].append(Counter(w))
common={s:sort(reduce(lambda a,b:a&b,z).elements()) for s,z in past.items()}
assert len(hist)==630 and len(common)==179
def pool(s,b): return sort(common[s]+(() if b<0 else (b,)))
for i in I:
 assert common[K[i]]==common[K[i]+1]==W(i)
 assert all(common[s]==U(i) for s in (t[i], K[i]+2,K[i]+3,K[i]+4,K[i]+5))
 for a in range(4,6):
    cap=set.intersection(*(set(combinations(pool(K[i]+1,j),a)) for j in I if j!=i))
    cap&=set(combinations(pool(K[i],0),a))
    assert cap==set(combinations(W(i),a))
assert (alpha/beta)==F(82,92)
special={K[i]+u for i in I for u in (0,1)}
others=[m for m in hist.values() if m.keys().isdisjoint(special)]
assert len(others)==561 and set.union(*(set(m) for m in others))==set(past)-special
for perm in permutations(I):
 a=(0,)+perm
 acc=Counter()
 for i,tail in enumerate(('002344','001344','001244','001233','012344','001234'),1):
    m=hist[sort(a[int(z)] for z in tail[:5])+(a[int(tail[-1])],)]
    if i<=4: assert {k:p*672 for k,p in m.items() if k in special}=={K[a[i]]:82,K[a[i]]+1:92}
    if i==6:acc.subtract(m)
    else:acc.update(m)
 assert min(acc.values())>=0
 assert all(not acc[K[i]] and 672*acc[K[i]+1]==92 for i in I)
print('PASS 630 six-letter representatives, intersections for h, N/R, C, Z, X, 561 histories, 24 signed rows')

# For non-universal y, the skip mass on y in units 1/56 equals
# the number of copies of y in the seven-letter past.
# For v of length four and v+c non-universal, the total read
# at v for input c equals the number of copies of v in that past.
# For v=U_i use input i (full output), so the skip absorbs an extra
# min_d count(U_d). For 0rrb use input zero. Only the particular branches
# in the targets need to be residual-free to interpret read as preparation.
# A state with fewer than five common symbols cannot skip letter seven:
# an output at a stop after seven would lack any common five-subword.
eqs=defaultdict(list)
targets={W(i) for i in I}|{sort(U(i)+(r,)) for i,r in permutations(I,2)}
targets|={sort((0,r,r,b)) for r,b in permutations(I,2)}
targets.update(U(i) for i in I)
def row(v,mu,b):
   return {(s,k):a for s,a in mu.items() for k in (-1,b) if v in avail[s,k]}
avail={(s,b):set() if b==-1 and len(common[s])<5 else {v for size in (4,5) for v in combinations(pool(s,b),size) if v in targets} for s in past for b in (-1,*A)}
for w,mu in hist.items():
 for b in A:
    y=sort(w+(b,))
    counts=Counter(v for n in (4,5) for v in combinations(y,n) if v in targets)
    for v,z in counts.items():
       if len(v)==4 and len(set(v))==4:
          z-=min(Counter(combinations(y,4))[U(d)] for d in A)
       vec=row(v,mu,b)
       assert vec or z==0
       if z:vec[unit]=-z
       eqs[v].append(vec)
def trim(vec,B):
   vec=dict(vec)
   while vec:
      k=max(vec)
      if k not in B:break
      q=vec[k]
      for m,c in B[k].items():
         p=vec.get(m,0)-c*q
         if p:vec[m]=p
         elif m in vec:del vec[m]
   return vec
# Anchors from [C] section 3: S at H=(75,0), and sigma_i at L_{a,r}.
# The other W anchor follows from the mass, P and F of M_i, see REPORT.ru.md.
for i in I:
 eqs[W(i)].extend([{(75,0):F(1),unit:-3},{(K[i],-1):alpha,unit:-9}])
 for r in I:
    if r==i: continue
    for a0 in set(I)-{r,i}: eqs[sort((r,)+U(i))].append({(132+2*a0,r):F(1),unit:-2})

for v in [U(i) for i in I]:
 extra=[{k:F(1)} for eq in eqs[v] if unit not in eq for k in eq]
 eqs[v].extend(extra)
bases={}
for v in sorted(targets,key=lambda v:(-len(v),v)):
 # The E anchor for 0rrb follows from previously solved skip systems
 # and the E block value 3, with no residual at 0rrb on E.
 if len(v)==4 and len(set(v))==3:
    r,=set(x for x in v if v.count(x)==2)
    assert r in I
    extra=set(I)-set(v)
    assert len(extra)==2
    for i in extra:
       assert not trim({(75,r):1,unit:-3},bases[sort((r,)+U(i))])
    eqs[v].append({(75,r):F(1),unit:-F(3+2*3,3)})
 B={}
 for eq in eqs[v]:
    rem=trim(eq,B)
    if rem:
       k=max(rem)
       assert k!=unit
       B[k]={t:F(c)/rem[k] for t,c in rem.items()}
 bases[v]=B
print('Projected systems',len(targets),'ranks',dict(Counter(len(b) for b in bases.values())))
checked=Counter()
def test(tag,v,coeffs,rhs):
   rr=trim({**coeffs,unit:-rhs} if rhs else coeffs,bases[v])
   assert not rr,(tag,v,rr)
   checked[tag]+=1
for i in I:
 test('X-U',U(i),{(K[i]+2,0):4,(t[i],0):-1,**{(K[i]+u,0):-1 for u in (3,4,5)}},0)
 test('34-complete-U',U(i),{(K[i],0):alpha,(K[i]+1,-1):-beta,(K[i]+1,0):-beta,(t[i],0):omega},12)
 test('N-C-complete-U',U(i),{(K[i],0):alpha,(K[i]+2,0):gamma},18)
 test('35-skip-hQ',W(i),{(K[i]+1,-1):beta,(K[i]+1,i):beta},9)
 test('skip11',W(i),{(K[i],0):alpha,(K[i]+2,0):gamma},9)
for i,r in permutations(I,2):
 y=sort((r,)+U(i))
 test('U-18',U(i),{(K[i],r):alpha,(K[i]+2,r):gamma},18)
 test('E-skip',y,{(75,r):1},3)
 test('transfer-skip',y,{(K[i]+2,r):gamma,(t[i],r):-omega,(K[i]+1,r):beta},9)
 test('X-skip',y,{(K[i]+2,r):4,(t[i],r):-1,**{(K[i]+u,r):-1 for u in (3,4,5)}},0)
for i,r,b in permutations(I,3):
 v=sort((0,r,r,b))
 test('X-read',v,{(K[i]+2,r):4,(t[i],r):-1,**{(K[i]+u,r):-1 for u in (3,4,5)}},0)
for r,b in permutations(I,2):
 v=sort((0,r,r,b))
 test('9sum',v,{(K[i]+off,r):coef for i in I if i not in (r,b) for off,coef in ((0,alpha),(2,gamma))},9)
print('PASS',sum(checked.values()),'consequences',dict(checked))
assert alpha*F(896,41)==24 and 24-13-2==9
assert 5*beta/46==omega and gamma==3*omega and 56*gamma==F(45,2) and 56*omega==F(15,2)
assert (12-4,18-4)==(8,14)
assert 12+3-9==6
assert 4*(9+14)+6*9-2*3-4*F(45,2)==50
print('PASS scales, scalar assembly of (33)-(35) with imported [C] and [R] inputs')

# Check the conversion from complete U to prepared U without assuming
# that F_j(N_i,U_i)=0 at j != i. Aggregate the prescribed profile
# from [W], Section 1, for 001234 followed by 0.
w=(0,0,1,2,3,4)
past7=sort(w+(0,))
assert common[75]==A
assert {s:9*x for s,x in hist[w].items()}=={75:F(3),**{K[i]+off:a for i in I for off,a in ((0,alpha),(2,gamma))}}
def masses(y):
    out=[Counter(combinations(sort(y+(c,)),5)) for c in A]
    skipped=reduce(lambda a,b:a&b,out)
    read=[]
    for c,dist in enumerate(out):
        rd=Counter()
        for word,n in (dist-skipped).items():
            v=list(word)
            v.remove(c)
            rd[tuple(v)]=n
        read.append(rd)
    return skipped,read
skip,read=masses(past7)
assert skip[A]==4
prep=reduce(lambda a,b:a&b,read)
assert all(sum((dist-prep).values())==4 for dist in read)
# At the (75,*) branch all possible prepared old parts are U_d.
# The same six-history with seventh input d and last input d
# forbids U_d since its complete read probability is zero.
for d in A:
    assert masses(sort(w+(d,)))[1][d][U(d)]==0
assert all(A not in combinations(pool(s,k),5) for s in hist[w] if s!=75 for k in (-1,0))
# [C], §3: on H=(75,0), 4 skips and 6 preparations of mass 3 each.
joint75=56-3*skip[A]-(4+6)*3
assert joint75==14
# [C], §§7-8: each N has at least 2 V and 2 T; all M total 12.
total=9*(4+F(68,3)*56/336)
assert total==70 and total-3*joint75-(4*2+4)==4*(2+2)
print('PASS 0012340: minimum full-output skip, ideal residual 4, profile total 70 in scaled units, all N residuals = 4')
