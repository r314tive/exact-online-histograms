"""Finite equalities and supports for the q-oscillation theorem, no proposed terminal table.
Run from unrestricted with python3 -IBS ref-upper-degree/upper.py.
The rank count and the price-14 classification are analytic inputs, not verified here.
"""
from pathlib import Path
import runpy, os, sys, platform
from fractions import Fraction as Q
from hashlib import sha256
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
folder=Path(__file__).resolve().parent
for name in ['ref-upper-degree/upper.py','common/rows.py','../constrained/face_check.py',
             '../constrained/echelon.py','../exact/data/machine179.json','../constrained/mean-face.json']:
 print('sha256',sha256((folder.parent/name).read_bytes()).hexdigest(),name)
globals().update({k:v for k,v in runpy.run_path(str(folder.parent/'common/rows.py')).items() if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
N=lambda i:(K[i],0)
Pr=lambda i:(K[i]+1,0)
Ci=lambda i:(K[i]+2,0)
Wi=lambda i:(W[i],0)
T=lambda j:word(0,0,0,j)
def deficit(i,b):
    v=word(0,0,0,*notin(i))
    terms=[lin((best,unit),(-1,row(prep)))for (w0,t0),(best,prep,n0)in cost.items()if t0==b and word(*w0)==v]
    for v0 in terms[1:]:eq((1,v0),(-1,terms[0]))
    return terms[0]
pvec={}
qvec={}
for i in I:
    e=[deficit(i,t)for t in sorted(notin(i))]
    for z in e[1:]:eq((1,z),(-1,e[0]))
    pvec[i]=lin((Q(1,4),e[0]),(-1,unit))
    qvec[i]=lin((1,deficit(i,0)),(-1,e[0]),(-4,unit))
for v in [pvec,qvec]:eq(*[(1,z)for z in v.values()],(-1,unit))
# Recheck the additional stop-seven fact outside the final-step equality system:
# skip histograms must be available on every reaching history. At 012340 each
# W_i has one possible contributor, with no second possible skip output.
import json
L0=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    w=tuple(int(c)for c in w)
    v=L0[Y.index(word(*w[:5]))]
    out=Counter()
    for part in (v['next_skip'],v['next_read'][w[-1]]):
        for k,r in part.items():
            n=672*Q(r)
            assert n.denominator==1
            out[int(k)]+=int(n)
    assert sum(out.values())==672
    return out
mu0=mu('012340')
feas={s:set(Y)for s in mu0}
all_mu=[]
for y0,c0 in product(Y,A):
    w=y0+(c0,)
    r0=mu(w)
    all_mu.append(r0)
    ans=[Counter(word(*z)for z in combinations((*w,c),5)) for c in A]
    low=ans[0].copy()
    for z in ans[1:]:low &= z
    if w==(0,1,2,3,4,0): low0=low.copy()
    for s in r0.keys()&feas.keys():feas[s].intersection_update(low)
for i in I:
    assert {s for s,g in feas.items()if skip(i)in g}=={K[i]}
    assert feas[K[i]]=={skip(i)} and mu0[K[i]]==82 and low0[skip(i)]==1
    assert 56*Q(1,21)/Q(82,672)==Q(896,41)
print('PASS seventh stopping laws force all M masses 24')
basis.fill([lin((alpha,mass(K[i])),(-24,unit)) for i in I],ignore=(-1,))
assert basis.reduce(unit)==unit
for i in I:
    eq((beta,mass(K[i]+1)),(-24,unit))
    assert 56*alpha-24==Q(75,2) and 56*beta-24==45
special={K[i]+d for i in I for d in (0,1)}
noK=[r0 for r0 in all_mu if not set(K.values())&r0.keys()]
assert len(noK)==561 and set.union(*(set(r0)for r0 in noK))==set(range(179))-special
m1=['002344','001344','001244','001233']
signed=sum((mu(w)for w in m1+['012344']),Counter())
signed.subtract(mu0)
assert min(signed.values())>=0
for i,w0 in enumerate(m1,1):
    m0=mu(w0)
    assert {k:m0[k]for k in m0 if k in special}=={K[i]:82,K[i]+1:92}
    assert signed[K[i]]==0 and signed[K[i]+1]==92
assert Q(82,92)==alpha/beta
print('PASS scaled N=75/2, M=h=24, Q=R=P*=45; 561 outside histories, 4 special histories and signed row')
def info(ab,c):return {v for a0,v in sp[ab] if a0==c}
stars=lambda i:{V(i,j)for j in notin(i)}
Ts=lambda i:{T(j)for j in notin(i)}
def nonres(z):return {p for p in sp[z] if p[0]<0}
budget=[]
for i in I:
    pi,q=Pr(i),Qb(i)
    admissible={(-1,skip(i)),(-2,U[i])}|{(-2,v)for v in stars(i)}
    ext=admissible|{(-2,v)for v in Ts(i)}|{(-1,word(0,*v))for v in stars(i)}
    assert sp[h(i)]==admissible and nonres(N(i))==nonres(pi)==ext
    assert info(M(i),i)==stars(i) and info(N(i),i)=={U[i]} and info(pi,i)==Ts(i)
    assert info(pi,0)<=Ts(i)|{U[i]} and info(N(i),0)<=Ts(i)|stars(i)|{U[i]}
    assert info(q,0).isdisjoint({U[i]})
    assert nonres(M(i))==admissible-{(-2,U[i])}
    eq((alpha,F(N(i),i,U[i])),(-4,unit))
    eq((beta,F(q,i,U[i])),(-Q(3,2),unit))
    eq((alpha,S(N(i),skip(i))),(gamma,S(Ci(i),skip(i))),(-9,unit))
    eq((alpha,P(N(i),U[i])),(gamma,P(Ci(i),U[i])),(-14,unit))
    eq((beta,S(h(i),skip(i))),(beta,S(q,skip(i))),(-9,unit))
    eq((beta,P(h(i),U[i])),(beta,P(q,U[i])),(-6,unit))
    eq((alpha,P(N(i),U[i])),(-beta,P(h(i),U[i])),(-beta,P(pi,U[i])),(omega,P(Wi(i),U[i])),(-8,unit))
    eq(*[(omega,(S if c==-1 else P)(Wi(i),t))for c,t in sp[Wi(i)]],(-Q(15,2),unit))
    assert Wi(i)in pure
    budget.extend([(alpha,P(N(i),U[i])),(alpha,S(N(i),skip(i))),*((alpha,P(N(i),V(i,j))) for j in notin(i))])
    common=set.intersection(sp[N(i)],*(sp[R(i,j)]for j in notin(i)))
    assert {(c,v)for c,v in common if c<0}==admissible
    for j in notin(i):
        assert info(pi,j)=={U[i],T(j)} and info(N(i),j)<=stars(i)|Ts(i)
        assert U[i]not in info(q,j) and word(j,*U[i]) not in info(q,-1)
        for t in notin(i,j):
            assert U[i]not in info(R(i,t),j) and word(j,*U[i]) not in info(R(i,t),-1)
        assert word(j,*U[i]) in info(R(i,j),-1) # avoid input equal to its branch
        assert U[i]not in info(Qb(j),i)  # D_i cannot be used on Q_j
        assert stars(i)-info(Qb(j),i) # X_i cannot be used on Q_j
        eq((beta,F(pi,i,T(j))),(1,qvec[j]),(-1,unit))
        eq((beta,F(pi,j,T(j))),(-1,qvec[i]))
        eq((beta,F(pi,j,U[i])),(-2,unit))
        v=V(i,j)
        eq((alpha,P(N(i),T(j))),(beta,P(pi,T(j))),(-5,unit),(-1,qvec[j]))
        eq((alpha,S(N(i),word(0,*v))),(beta,S(pi,word(0,*v))),(-9,unit))
        eq((alpha,P(N(i),v)),(alpha,P(N(j),v)),(gamma,P(Ci(i),v)),(gamma,P(Ci(j),v)),(alpha,F(M(i),i,v)),(-9,unit))
        eq((beta,P(h(i),v)),(beta,P(q,v)),(beta,P(h(j),v)),(beta,P(Qb(j),v)),(alpha,F(M(i),i,v)),(-9,unit))
        eq(*[(alpha,P((K[l],j),v)) for l in I]) # j absent in v
        for c in A:
            eq((alpha,F(N(i),c,T(j))),(beta,F(pi,c,T(j))),(1,qvec[j]),(-1,unit))
            for t in notin(i):
                assert info(R(i,t),i)=={U[i]} and info(R(i,t),j)<=stars(i)
                assert info(R(i,t),0)<=stars(i)|{U[i]}
                eq((beta,F(R(i,t),i,U[i])),(-2,unit))
                eq((beta,F(R(i,t),c,v)),(-alpha,F(N(i),c,v)))
                eq((beta,F(R(i,t),c,v)),(alpha,F(M(i),c,v)),(-alpha,F(M(i),i,v)))
eq(*budget,(-50,unit))
for b in I:
  for v in shared:
    eq(*[(alpha,P((K[l],b),v))for l in I],(-9*(b in v),unit))
print('PASS four rows, support restrictions, S,U,V fits, all c=0 residual identities and the 58 budget')
for i in I:
 for r0 in notin(i):
    for j in notin(i,r0):
        for k0 in notin(i,j):
            # Measured Y_i events, no possible skip W_r or preparation of lambda.
            for c,y in [(j,skip(i)),(k0,word(*V(i,j),k0))]:
                assert y!=skip(r0) and all(word(c,*t)!=y for t in stars(r0)|{U[r0]})
            assert skip(r0).count(r0)==0
for i in I:
    for c in A:
        for j in notin(i):
            assert word(c,*T(j)).count(0)>=3
        assert word(i,*V(i,next(iter(notin(i)))))!=skip(i)
print('PASS event exclusions, including possible lambda on Q_i')
# Scalar envelope, with no assumption that all intermediate inequalities are sharp.
g=Q(10,21)
w,n=Q(35,3),Q(49,6)
assert w+n==Q(119,6)
assert w+n+Q(63,2)+14*g==58
Vtotal=58-(w+n)-Q(1,2)-3*Q(23,2)
assert Vtotal==Q(19,6)
Wmax=45+Vtotal
limit=Wmax/(Wmax+2)
bounds={'D_j':Q(5,1)/Q(21,2),'M_j':Q(5,6),'D_r,Q_r':2/w+Q(2,7),
        'lambda':g/n+Q(2,7),'M_r':(2+(1+18/n)*g)/6+Q(2,7),'Q_j':(4+5*g)/7,
        'E_r':Q(50,53),'G_r small':Q(24,25),'G_r large':Q(2,7)+Q(2,3)}
assert limit==Q(289,301)
assert 1+20/n<=Q(7,2)
for label,val in bounds.items():
    assert val<limit,(label,val)
    print(label,val,'<',limit)
print('PASS scalar upper bound',limit)
