"""Finite equalities used in the width-188 cap proof. No upper table is used."""
from pathlib import Path
import runpy, os, platform, sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
ctx=runpy.run_path(str(Path(__file__).resolve().parents[1]/'common'/'triangle.py'))
globals().update({k:v for k,v in ctx.items()if not k.startswith('__')})
g=Q(15,112)
for i in I:
 s=skip(i)
 RR=(W[i],0)
 T0=center(i)
 # All these rows are pure, with the same star support.
 for z in [T0,h(i),*Bset(i)]:
  assert z in pure and sp[z]==sp[T0]
  assert sp[z]=={(-1,s),(-2,U[i])}|{(-2,v)for v in star(i)}
  eq((1,S(z,s)),*((1,P(z,v))for v in set(star(i))|{U[i]}),(-1,mass(z[0])) if z[1]==-1 else (1,mass(z[0])),(0 if z[1]==-1 else -56,unit))
 for z in [T0,*Bset(i)]:eq((1,mass(z[0])))
 for f,t in [(S,s),*[(P,v)for v in star(i)]]:
  eq((Q(4,3)*gamma,f(T0,t)),*((-g,f(z,t))for z in Bset(i)))
 eq((alpha,S(N(i),s)),(gamma,S(T0,s)),(-9,unit))
 eq((beta,S(Pstar(i),s)),(-g,S(RR,s)),(-alpha,S(N(i),s)),(-beta,S(Qb(i),s)))
 eq((beta,P(Pstar(i),U[i])),(-g,P(RR,U[i])),(gamma,P(T0,U[i])),(-beta,P(Qb(i),U[i])))
 eq((gamma,P(T0,U[i])),(alpha,P(N(i),U[i])),(-14,unit))
 eq((beta,P(h(i),U[i])),(beta,P(Qb(i),U[i])),(-6,unit))
 for j in sorted(notin(i)):
  v=V(i,j)
  eq((beta,P(Pstar(i),v)),(-g,P(RR,v)),(alpha,P(N(i),v)),(-beta,P(Qb(i),v)),(2*gamma,P(T0,v)),(-12,unit))
  # First event of the q dual, P* + N = 15; impossible on labels also used at B_t.
  T=word(0,0,0,j)
  X=word(*T,i)
  Y0=word(0,*v)
  assert not F(N(i),i,T) and not S(N(i),X) and not S(Pstar(i),X)
  eq((beta,P(Pstar(i),T)),(alpha,P(N(i),T)),(beta,F(Pstar(i),i,T)),(-6,unit))
  eq((beta,S(Pstar(i),Y0)),(alpha,S(N(i),Y0)),(-9,unit))
  for t in notin(i):
   for z in (B(t),R(i,t)):
    assert all((c,m)not in sp[z] for c,m in [(-2,T),(i,T),(-1,X),(-1,Y0)])
  # Pair with doubled j. Remove the j-th auxiliary row.
  a,b=Z(j,i)
  rows=[(Q(3,2),(a[0],0)),(alpha,(b[0],0))]
  omit=K[i]+3+sorted(notin(i)).index(j)
  for _,z in rows:
   assert z in pure and foot(z)&shared==star(i)
   assert {h0 for c,h0 in sp[z]if c==-1 and h0.count(0)>=2}=={s}|{word(0,0,j,j,x)for x in notin(i,j)}
  for k in sorted(notin(i)):
   v=V(i,k)
   def adj(z):
    return lin((1,P(z,v)),*((-Q(2,3),S(z,word(*v,x)))for x in notin(i,k)))
   eq(*[(w,adj(z))for w,z in rows],*[(g,adj(z))for z in Bset(i)if z[0]!=omit],(-6,unit))
   for w,z in rows:eq((3,adj(z)),(-1,proj(z,v)),(-1,S(z,s)))
  print(i,j,'paired states',a[0],b[0],'omitted',omit)
print('PASS all C, auxiliary, P*, N, h, Q relations, q events and 36 paired identities')
