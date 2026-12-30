'''Independent consequences from the original optimal face and six-letter law.'''
import hashlib, json, os, platform, runpy, sys
from pathlib import Path
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as Q
assert __debug__ and os.nice(0)>=15
print(platform.platform(), platform.machine(), sys.version.replace('\n',' '), 'nice', os.nice(0))
d=Path(__file__).resolve().parent
u=d.parent
for fn in ['stop-seven/displaced.tex','shorter-q/edits.tex','shorter-q/rank.tex','shorter-q/sensitivity.tex','ref-upper-degree/RESULT.ru.md','ref-upper-degree/upper.py','common/rows.py','../constrained/face_check.py','../constrained/echelon.py','../exact/data/machine179.json','../constrained/mean-face.json','ref-289/audit.py']:
 print('sha256',hashlib.sha256((u/fn).read_bytes()).hexdigest(),fn)
G=runpy.run_path(str(u/'common/rows.py'))
globals().update({n:G[n] for n in ('K','I','A','U','W','X','Y','S','P','F','basis','sp','lp','allow','eq','row','lin','unit','cost','col','face','mass','notin','V','word','skip','M','h','R','Qb','shared')})
N=lambda i:(K[i],0)
Pr=lambda i:(K[i]+1,0)
C0=lambda i:(K[i]+2,0)
H0=lambda i:(W[i],0)
T=lambda j:word(0,0,0,j)
alpha,beta,gamma,omega=[Q(v,112)for v in [123,138,45,15]]
special=set(K.values()) | {s+1 for s in K.values()}
active={z for z in sp if z[0]in special and (z[0]not in K.values()or z[1]not in I)}
assert len(active)==32
def scale(z):return alpha if z[0]in K.values() else beta
def ss(z,c):return {v for a,v in sp[z] if a==c}
def dd(i,b):
 w=word(0,0,0,*notin(i))
 hits=[lin((t,unit),(-1,row(v))) for (w0,c),(t,v,_) in cost.items() if c==b and word(*w0)==w]
 for r in hits[1:]:eq((1,r),(-1,hits[0]))
 return hits[0]
p,q={},{}
for i in I:
 b=min(notin(i))
 p[i]=lin((Q(1,4),dd(i,b)),(-1,unit))
 q[i]=lin((1,dd(i,0)),(-1,dd(i,b)),(-4,unit))
for z in [p,q]:eq(*[(1,v) for v in z.values()],(-1,unit))
L=json.loads((u.parent/'exact/data/machine179.json').read_text())['layers'][0]
def mu(string):
 w=tuple(int(c)for c in string)
 a=L[Y.index(word(*w[:5]))]
 out=Counter()
 for source in (a['next_skip'],a['next_read'][w[-1]]):
  for k,v in source.items():out[int(k)]+=672*Q(v)
 assert sum(out.values())==672
 return +out
for suffix in ['001234','012340']:
 z=Counter()
 for w in ['002344','001344','001244','001233','012344']:z.update(mu(w))
 z.subtract(mu(suffix))
 assert min(z.values())>=0
 assert all(z[s]==0 and z[s+1]==92 for s in K.values())
 print('PASS signed identity using',suffix,'support',len(+z))
print('same six-letter laws?',mu('001234')==mu('012340'))
for i,m in zip(I,['002344','001344','001244','001233']):
 assert {k:v for k,v in mu(m).items()if k in special}=={K[i]:82,K[i]+1:92}
assert alpha*92==beta*82
cover=set()
count=0
possible={s:set(Y) for s in mu('012340')}
for y,c in product(Y,A):
 w=(*y,c)
 r=mu(w)
 if set(r).isdisjoint(K.values()):
  count+=1
  cover.update(r)
 for s in possible.keys() & r.keys():
  possible[s].intersection_update({word(*z)for z in combinations(w,5)})
assert count==561 and cover==set(range(179))-special
for i in I:
 assert {s for s,v in possible.items() if skip(i)in v}=={K[i]}
 assert possible[K[i]]=={skip(i)}
 # 012340 has exactly one such histogram as a 5-subset. Seventh
 # letter i rules out read-side contribution to this output.
 assert mu('012340')[K[i]]==82
 assert sum(word(*v)==skip(i) for v in combinations([0,1,2,3,4,0,i],5))==1
 assert alpha*56*Q(672,82)*Q(1,21)==24
print('PASS seventh stop, special and 561 outside histories')
basis.fill([lin((alpha,mass(K[i])),(-24,unit)) for i in I],ignore=(-1,))
assert basis.reduce(unit)==unit
for i in I:
 eq((beta,mass(K[i]+1)),(-24,unit))
 assert 56*alpha-24==Q(75,2) and 56*beta-24==45
# No residual V, T outside these branches. h_i supports no residual.
for z in set(sp)-active:
 assert all(ss(z,c).isdisjoint(shared | {T(j)for j in I}) for c in A)
for i in I:
 assert not any(ss(h(i),c)for c in A)
 assert set.intersection(*(ss(z,-2)for z in [N(i),*[R(i,k)for k in notin(i)]]))==ss(h(i),-2)=={U[i]}|{V(i,k)for k in notin(i)}
 assert ss(h(i),-1)=={skip(i)}
 assert ss(M(i),i)=={V(i,j)for j in notin(i)}
 for j in I:
  assert ss(M(i),i)-ss(Qb(j),i)
  if i!=j:assert U[i]not in ss(Qb(j),i)
 for z in [N(i),Pr(i)]:
  assert ss(z,-1)=={skip(i)}|{word(0,*V(i,j))for j in notin(i)}
  assert ss(z,-2)==ss(h(i),-2)|{T(j) for j in notin(i)}
  assert ss(z,0)<=({U[i]}|{T(j)for j in notin(i)}|({V(i,j)for j in notin(i)}if z==N(i)else set()))
 for j in notin(i):
  assert ss(Pr(i),j)=={U[i],T(j)} and U[i]not in ss(N(i),j)
  assert ss(R(i,j),i)=={U[i]}
  assert ss(R(i,j),0)<={U[i]} | {V(i,k) for k in notin(i)}
  for k in notin(i,j):
   for z in [Qb(i),R(i,j)]:
    assert word(*U[i],k)not in ss(z,-1) and U[i]not in ss(z,k)
   assert word(*U[i],j)in ss(R(i,j),-1)
   for r in notin(i,j):
    for c,y in [(j,skip(i)),(k,word(k,*V(i,j)))]:
     assert y!=skip(r) and y not in {word(c,*v)for v in ss(h(r),-2)}
 assert U[i]not in ss(Qb(i),0)
for z1,z2 in combinations([z for i in I for z in [N(i),Pr(i)]],2):
 assert any(ss(z1,c).isdisjoint(ss(z2,c))for c in A)
print('PASS private labels, incompatible inputs, excluded skip, support on Q at every i')
# Derive differences directly, eliminating all stationary off-branch variables.
activecols={j for t,j in col.items() if len(t)==4 and t[:2]in active}
def delta(r):return {j:v for j,v in r.items()if j in activecols}
rr=[delta(r) for r,(a,b)in zip(lp.rows,lp.bounds) if a==b]
B=face['Basis']()
rank=B.fill([r for r in rr if r])
def zero(z):
 rem=B.reduce(delta(z))
 assert not rem,rem
def O(z,c,y):
 out=S(z,y)
 if c in y:
  v=list(y);v.remove(c);v=tuple(v)
  out=lin((1,out),(1,P(z,v)),(1,F(z,c,v)))
 return out
for i in I:
 zero(F(Pr(i),0,U[i]))
 for j in notin(i):
  zero(F(R(i,j),0,U[i]))
  zero(lin((beta,P(R(i,j),V(i,j))),(-beta,P(Qb(i),V(i,j)))))
  for c,y in product(A,Y):
   t=lin((alpha,O(M(i),c,y)),(beta,O(h(i),c,y)))
   zero(lin((1,t),(beta,O(R(i,j),c,y))))
   zero(lin((1,t),(beta,O(Qb(i),c,y))))
   zero(lin((1,t),(alpha,O(N(i),c,y)),(beta,O(Pr(i),c,y))))
print('PASS homogeneous projection with arbitrary p and q, all three transfers, F0(R,U), F0(P*,U), active',len(activecols),'rank',rank)
vol=[]
for i in I:
 eq((alpha,S(N(i),skip(i))),(gamma,S(C0(i),skip(i))),(-9,unit))
 eq((beta,S(h(i),skip(i))),(beta,S(Qb(i),skip(i))),(-9,unit))
 eq((alpha,P(N(i),U[i])),(gamma,P(C0(i),U[i])),(-14,unit))
 eq((beta,P(h(i),U[i])),(beta,P(Qb(i),U[i])),(-6,unit))
 eq((alpha,P(N(i),U[i])),(-beta,P(h(i),U[i])),(-beta,P(Pr(i),U[i])),(omega,P(H0(i),U[i])),(-8,unit))
 assert all(c<0 for c,v in sp[H0(i)])
 eq(*[(omega,(S if c==-1 else P)(H0(i),v)) for c,v in sp[H0(i)]],(-Q(15,2),unit))
 vol.extend([(2,unit),(alpha,S(N(i),skip(i))),(alpha,P(N(i),U[i]))])
 eq((alpha,F(N(i),i,U[i])),(-4,unit))
 eq((beta,F(Qb(i),i,U[i])),(-Q(3,2),unit))
 eq(*[(alpha,F(M(i),i,V(i,j))) for j in notin(i)],(-2,unit),(-4,p[i]))
 eq(*[(beta,P(h(i),V(i,j)))for j in notin(i)],*[(beta,P(Qb(i),V(i,j)))for j in notin(i)],(-12,unit))
 for j in notin(i):
  eq((beta,F(Pr(i),j,U[i])),(-2,unit))
  eq((beta,F(Pr(i),i,T(j))),(1,q[j]),(-1,unit))
  eq((alpha,P(N(i),T(j))),(beta,P(Pr(i),T(j))),(-5,unit),(-1,q[j]))
  v=V(i,j)
  vol.append((alpha,P(N(i),v)))
  eq((alpha,S(N(i),word(0,*v))),(beta,S(Pr(i),word(0,*v))),(-9,unit))
  eq((alpha,P(N(i),v)),(alpha,P(N(j),v)),(gamma,P(C0(i),v)),(gamma,P(C0(j),v)),(alpha,F(M(i),i,v)),(-9,unit))
  eq((beta,P(h(i),v)),(beta,P(h(j),v)),(beta,P(Qb(i),v)),(beta,P(Qb(j),v)),(alpha,F(M(i),i,v)),(-9,unit))
  for c in A:
   eq((alpha,F(N(i),c,T(j))),(beta,F(Pr(i),c,T(j))),(1,q[j]),(-1,unit))
   for k in notin(i):
    eq((beta,F(R(i,k),c,v)),(-alpha,F(N(i),c,v)))
    eq((alpha,F(M(i),c,v)),(beta,F(R(i,k),c,v)),(-alpha,F(M(i),i,v)))
eq(*vol,(-58,unit))
for v,b in product(shared,I):eq(*[(alpha,P((K[l],b),v))for l in I],(-9*(b in v),unit))
print('PASS mass 58, N+P*, full reads all inputs, arbitrary p and q')
