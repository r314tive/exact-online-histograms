"""Finite equalities used for Lp >= 2/9. No attaining table or LP solver."""
import json, os, sys, runpy, platform
from pathlib import Path
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
wd=Path(__file__).resolve().parent
globals().update({k:v for k,v in runpy.run_path(str(wd.parent/'common'/'rows.py')).items() if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
N=lambda i:(K[i],0)
Pstar=lambda i:(K[i]+1,0)
def info(z,c):return {v for x,v in sp[z] if x==c}
first=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    rr=first[Y.index(word(*w[:5]))]; z=Counter()
    for r in (rr['next_skip'],rr['next_read'][w[5]]):
        for s,c in r.items(): z[int(s)]+=672*Q(c)
    assert sum(z.values())==672 and all(a.denominator==1 for a in z.values())
    return z
# Reconstruct the coverage of the 171 states, the ordinary and special support
# exclusions and the actual four positive histories used for n = h + t_b.
special={K[j]+u for j in I for u in (0,1)}
histories=[mu(y+(c,))for y in Y for c in A]
other=[z for z in histories if not z.keys()&special]
assert len(other)==561 and set.union(*(set(r)for r in other))==set(range(179))-special
assert all(not(info(z,c)&shared) for z in sp for c in A if z[0]not in special)
for j in I:
    for s in K.values():
        assert all(not(info((s,j),c)&shared) for c in A)
    for v in shared:
        eq(*[(alpha,P((s,j),v)) for s in K.values()],(-9*int(j in v),unit))
m1=['002344','001344','001244','001233']
m2=['012344','001234']
number=lambda w:tuple(map(int,w))
for i,w in enumerate(m1,1):
    m0=mu(number(w))
    assert {k:m0[k]for k in m0 if k in special}=={K[i]:82,K[i]+1:92}
m0=mu(number(m2[1]))
assert {k:m0[k]for k in m0 if k in special}=={K[i]:82 for i in I}
assert Q(82,92)==alpha/beta
for i in I:
    swap=lambda w:tuple(({4:i,i:4}).get(t,t) for t in number(w))
    z=sum((mu(swap(w)) for w in m1+m2[:1]),Counter())
    z.subtract(mu(swap(m2[1])))
    assert all(v>=0 for v in z.values())
    assert all(z[K[j]]==0 and z[K[j]+1]==92 for j in I)
    for j,k in combinations(notin(i),2):
        tags={(s,t)for s in +z for t in (0,-1)
              if {(-2,V(i,j)),(-2,V(i,k))}<=sp.get((s,t),set())and any(c>=0 for c,v in sp[s,t])}
        assert tags=={Pstar(i)}
    assert info(Pstar(i),i)<={word(0,0,0,j)for j in notin(i)}
print('PASS 561 histories, 171 other states, 4 transfer rows with 82/92, 12 rho tests')
# The 854 branches, independently assembled as in rank187/premises.py.
us={(s,c)for s,c in pure if sp[s,c]<={(-2,u)for u in U.values()}}
fm={(K[i]+k,j) for i,j in permutations(I,2) for k in (3,4,5)}
fm.update((s,-1) for i in I for j in U[i]for s,b in Z(i,j))
cs={(K[i]+k,j) for i,j in permutations(I,2) for k in (0,2)}
groups=defaultdict(set)
for y,c,b in product(Y,A,A):
    branches={(s,t)for s in mu(y+(c,))for t in (b,-1)if (s,t)in sp}
    if branches<=pure: groups[word(*y,c,b)]|=branches
safe={z for z in groups if not any(sub(i,j)in set(combinations(z,5)) and word(i,i,k,k,t) in set(combinations(z,5)) for i,j,k,t in permutations(I))}
all854=set.union(*(groups[z]for z in safe))|fm|cs|us|{z for z in pure if foot(z)&shared}
assert len(safe)==275 and len(all854)==854 and all854<=pure
print('PASS selection 854, chosen F and C rows',len(fm),len(cs))
# Resources on N and the constant skip outside a.
budget=[]
for i in I:
    v=U[i];z=(K[i]+2,0);w=(W[i],0)
    eq((alpha,S(N(i),skip(i))),(gamma,S(z,skip(i))),(-9,unit))
    eq((alpha,P(N(i),v)),(gamma,P(z,v)),(-14,unit))
    eq((alpha,P(N(i),v)),(-beta,P(h(i),v)),(-beta,P(Pstar(i),v)),(omega,P(w,v)),(-8,unit))
    eq((beta,P(Qb(i),v)),(beta,P(h(i),v)),(-6,unit))
    eq(*[(omega,(S if c==-1 else P)(w,t)) for c,t in sp[w]],(-Q(15,2),unit))
    assert w in pure
    budget.extend([(alpha,P(N(i),v)),(alpha,S(N(i),skip(i))),*((alpha,P(N(i),V(i,j))) for j in notin(i))])
    rs=[R(i,j)for j in notin(i)]
    assert set.intersection(*(info(t,-1)for t in rs))=={skip(i)}
    assert set.intersection(*(info(t,-2)for t in rs))=={v}|{V(i,j)for j in notin(i)}
    for j in notin(i):
        assert word(*V(i,j),j)==skip(i) and word(*v,j)!=skip(i)
        eq((beta,P(R(i,j),V(i,j))),(-beta,P(Qb(i),V(i,j))))
        eq((beta,F(R(i,j),j,V(i,j))),(-alpha,F(M(i),i,V(i,j))))
eq(*budget,(-50,unit))
print('PASS N total 50, 4 local U lower bounds and 12 D observable events')
# Here j is the block of the moving row, b is its centre.
missing=set()
for j,b in permutations(I,2):
    col=[]
    for i in notin(j,b):
        l,=notin(j,b,i)
        z=(K[i]+2,j);w=(W[i],j);z0=(K[i],j);r=R(i,j)
        q=sub(j,i)
        zb=a(j,b);zl=a(j,l)
        col.extend([(alpha,P(z0,zb)),(gamma,P(z,zb))])
        for branch in [z,w,*((K[i]+t,j)for t in (3,4,5))]:
            assert sp[branch]=={(-1,q),(-2,U[i]),(-2,zb),(-2,zl)}
            assert (foot(branch)&shared)==set() and foot(branch)<=edges(j)
            assert proj(branch,n(j,b))=={}
            eq((1,proj(branch,zl)),(-3,P(branch,zl)),(1,S(branch,q)))
        assert z in all854
        if w not in all854:missing.add(w)
        # W follows also from Z and the three selected F rows if necessary.
        for value in (lambda ab:P(ab,zl),lambda ab:S(ab,q)):
            eq((4,value(z)),(-1,value(w)),*[(-1,value((K[i]+t,j)))for t in (3,4,5)])
        eq((gamma,S(z,q)),(-omega,S(w,q)),(beta,S(r,q)),(-9,unit))
        eq((beta,P(r,U[i])),(-beta,P(Qb(i),U[i])),(-1,unit),
           (Q(4,3)*beta,S(r,q)),(-gamma,P(z,zb)),(omega,P(w,zb)),
           (-gamma/3,proj(z,zl)),(omega/3,proj(w,zl)))
    eq(*col,(-9,unit))
    # Centre row in block j. Its 0b coordinate is nonzero if the two
    # centre preparations vanish. U<=18 gives S>=9/2 in gamma units.
    z=(K[b]+2,j)
    eq((alpha,P((K[b],j),U[b])),(gamma,P(z,U[b])),(-18,unit))
    eq((gamma,S(z,sub(j,b))),(gamma,P(z,U[b])),*[(gamma,P(z,a(j,k)))for k in notin(j,b)],(-Q(45,2),unit))
    eq((1,proj(z,n(j,b))),(1,S(z,sub(j,b))))
    for k in notin(j,b):
        eq((1,proj(z,a(j,k))),(-3,P(z,a(j,k))),(1,S(z,sub(j,b))))
assert not missing
print('PASS 12 central-column sums = 9, 24 R-U identities, selected centres, W missing from 854',sorted(missing))
# Contributions in terms of E>=0 and eps>=0.
assert Q(34,3)==Q(23,6)+Q(3,2)*5
assert Q(34,3)==51*Q(2,9) and 2>=2*Q(2,9) and Q(2,3)>Q(2,9)
assert Q(23,6)/Q(69,4)==Q(2,9) and Q(3,4)/(Q(75,2)-Q(69,4))==Q(1,27)
print('PASS exact fractions for the floor 2/9 and the threshold 1/27')
print('Analytic inputs: rank deletion and centre existence, the 14-supplier classification, and column transfer.')
