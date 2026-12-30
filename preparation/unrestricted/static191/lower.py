"""Finite premises for the lower bound on varying final rows at fixed p.
The only external inputs are the prefix of D and its mean-optimal dual."""
from pathlib import Path
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
src=runpy.run_path(str(here.parent/'critique30/audit.py'))
globals().update({k:v for k,v in src.items() if not k.startswith('_') and k!='here'})
K=dict(zip(I,(45,34,27,21)))
H0=lambda i:(K[i],-1)
M=lambda i:(K[i]-1,-1)
N=lambda i:(K[i]-1,0)
P=lambda i:(K[i],0)
R=lambda i,b:(K[i],b)
T=lambda i:(0,0,0,i)
m=Q(224,123);r=Q(112,69);a=Q(123,112);b=Q(69,56)
def verify():
 tab,reduce=affine()
 def supp(ab,c):return {w for k,w in tab.get(ab,{}) if k==c}
 def eq(ab,c,v,rhs):
  t=tab[ab][c,v];assert not reduce({t:1,-1:-rhs})
 def active(ab):return any(c>=0 for c,v in tab.get(ab,{}))
 gr=groups()[1]
 branches=[]
 for i in I:
  w=(0,0,0,*[j for j in I if j!=i])
  for k in [0,*[j for j in I if j!=i]]:
   z=canon((*w,k))
   mus=[dist for (y,h,dist) in gr if y==k and h==z]
   assert len(mus)==1
   weights={(s,t):weight for s,weight in mus[0] for t in (-1,k) if active((s,t))}
   assert weights=={M(i):a,N(i):a,P(i):b} if k==0 else weights=={M(i):a,R(i,k):b}
   demand,best=law(z)
   assert best==35
   for v in set(U)|{T(j)for j in I}:
    assert len({demand.get((c,v),0)for c in A})==1
  assert supp(N(i),i)=={U[i]}
  assert supp(P(i),i)<={T(j) for j in I if j!=i}
  assert U[i] not in supp(M(i),i)
  assert all(not set(map(T,I))&supp(M(i),c) for c in A)
  for k in I:
   if k==i:continue
   assert U[i] not in supp(N(i),k)
   assert supp(P(i),k)<={U[i],T(k)}
   eq(M(i),k,U[i],m)
   eq(P(i),k,U[i],r)
   assert supp(R(i,k),i)=={U[i]}
   eq(R(i,k),i,U[i],r)
  branches.extend((N(i),P(i)))
 print('PASS 16 history groups, N,P,M,R supports and masses')
 for u,v in combinations(branches,2):
  assert any(not supp(u,c)&supp(v,c) for c in A),(u,v)
 print('PASS all 28 pairs of N and P branches have a disjoint input')
 def edge(i,j):return (0,0,*sorted(set(I)-{i,j}))
 def Qb(i):return (K[i],i)
 def Rb(i):return R(i,i%4+1)
 def proportional(ab,t,cd,s):
  assert not reduce({tab[ab][t]:r,tab[cd][s]:-m})
 for i in I:
  assert supp(M(i),i)<={edge(i,j) for j in I if i!=j}
  assert all(not supp(M(i),c)&set(map(T,I)) for c in A)
  assert all(not supp(Rb(i),c)&set(map(T,I)) for c in A)
  assert all(not supp(Qb(i),c)&set(map(T,I)) for c in A)
  assert not any(U[c] in supp(M(i),c)for c in A)
  eq(Qb(i),i,U[i],Q(3,4)*r)
  for j in I:
   if j==i:continue
   v=edge(i,j)
   assert v not in supp(M(i),j)
   assert U[i] not in supp(Rb(j),i) and U[i] not in supp(Qb(j),i)
   assert not reduce({tab[M(i)][i,v]:1,tab[M(j)][j,v]:-1})
   proportional(M(i),(i,v),Qb(i),(j,v))
   proportional(M(i),(i,v),Rb(i),(j,v))
   assert any(not supp(M(i),c)&supp(M(j),c) for c in A)
   assert {h for h in I if v in supp(M(h),j)}=={j}
   assert {h for h in I if v in supp(Qb(h),j)}=={i}
 print('PASS graph, shared supports and 24 edge identities for moving labels')
if __name__=='__main__':verify()
