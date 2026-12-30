from pathlib import Path
import runpy, os
assert __debug__
ctx=runpy.run_path(str(Path(__file__).resolve().parents[1]/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items()if not k.startswith('__')})
alpha=Q(123,112)
beta=Q(69,56)
gamma=Q(41,336)
weight=Q(45,112)
N=lambda i:(K[i],0)
T0=lambda i:(K[i]+2,0)
for i,j,k,t in permutations(I):
 v=V(i,k)
 sk=word(0,0,j,j,t)
 z=(K[i],j)
 eq((alpha,P(z,v)),(beta,P(R(i,j),v)),(-beta,P(Qb(i),v)),(-6,unit))
 eq((alpha,S(z,sk)),(beta,S(R(i,j),sk)),(-9,unit))
 eq((beta,S(R(i,j),skip(i))),(-beta,S(Qb(i),skip(i))),(-alpha,S(B(j),skip(i))))
 eq((alpha,S((K[i],0),skip(i))),(Q(45,112),S((K[i]+2,0),skip(i))),(-9,unit))
 eq((beta,S(h(i),skip(i))),(beta,S(Qb(i),skip(i))),(-9,unit))
 assert sp[T0(i)]==sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,d))for d in notin(i)}
 eq((alpha,P(N(i),U[i])),(weight,P(T0(i),U[i])),(-14,unit))
 eq((weight,S(T0(i),skip(i))),(weight,P(T0(i),U[i])),
    *((weight,P(T0(i),V(i,d)))for d in notin(i)),(-Q(45,2),unit))
 eq((alpha,P(N(i),v)),(alpha,P(N(k),v)),(weight,P(T0(i),v)),
    (weight,P(T0(k),v)),(alpha,F(M(i),i,v)),(-9,unit))
 eq((beta,P(R(i,k),v)),(-beta,P(Qb(i),v)))
 eq(*((beta,P(h(d),V(i,d)))for d in notin(i)),*((beta,P(Qb(d),V(i,d)))for d in notin(i)),
    *((alpha,F(M(i),i,V(i,d)))for d in notin(i)),(-alpha,mass(K[i])),(9,unit))
 for z0 in (z,R(i,j)):
  assert foot(z0)&shared<={V(i,u)for u in notin(i)}
  assert {s for c,s in sp[z0]if c==-1 and s.count(0)==2 and len(set(s))==3}=={word(0,0,j,j,d)for d in (k,t)}
  eq((1,proj(z0,v)),(-3,P(z0,v)),(2,S(z0,sk)),(1,S(z0,skip(i))))
 assert not S(R(i,k),sk)
 assert not any(S(B(d),sk)for d in I)and not S(H,sk)
 assert {p for c,p in sp[B(j)]if c==-2 and p in shared}=={p for p in shared if j in p}
 assert {p for c,p in sp[B(j)]if c==-1 and p in set(map(skip,I))}=={skip(d)for d in notin(j)}
 print(i,j,k,t, 'OK')
assert Q(896,41)*alpha-9-6==9
print('PASS (B), (G), all 24 permutations, contacts, column identity conditional on fixed skip')
