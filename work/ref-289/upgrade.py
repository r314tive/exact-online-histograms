'''Additional linear checks for the improved diameter proof.'''
import runpy
from pathlib import Path
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('audit.py'))).items()if not k.startswith('__')})
print('sha256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'ref-289/upgrade.py')
def einc(i,j):
 v=V(i,j)
 return lin((alpha,P(N(i),v)),(-beta,P(R(i,j),v)),(-beta,P(h(i),v)))
def ibudget(i):
 return lin((2,unit),(alpha,S(N(i),skip(i))),(alpha,P(N(i),U[i])),
            *((alpha,P(N(i),V(i,j)))for j in notin(i)),
            *((1,einc(j,i))for j in notin(i)))
def rimage(i,c):
 # Output map for S,T,U on P*, replacing V by the incoming e-vectors.
 out={}
 def put(y,v):
  out[y]=lin((1,out.get(y,{})),(1,v))
 put(word(*U[i],c),lin((beta,F(Pr(i),c,U[i]))))
 for j in notin(i):
  v=V(i,j); t=T(j)
  put(word(*v,0),lin((beta,S(Pr(i),word(*v,0)))))
  put(word(*t,c),lin((beta,P(Pr(i),t)),(beta,F(Pr(i),c,t))))
  put(word(*v,c),einc(j,i))
 return out
for i in I:
 for j in notin(i):
  zero(lin((1,einc(i,j)),(1,einc(j,i))))
 for c in A:
  im=rimage(i,c)
  m=lin(*[(1,v)for v in im.values()])
  # einc equals the physical e up to an additive constant in the
  # difference space. Here the same coordinate representative occurs
  # on each side so the identity holds in the affine space itself.
  eq((1,m),(-1,ibudget(i)),(-Q(19,2),unit))
print('PASS pair cancellations, exact complementary mass M_i + incoming + 19/2')
for r in I:
 # All h outside the moving row are stationary.
 BB=face['Basis']()
 hs=[delta(S(h(i),skip(i))) for i in notin(r)]
 for i in notin(r):
  hs.extend(delta(P(h(i),v)) for v in ss(h(i),-2))
 BB.fill([z for z in rr+hs if z])
 def hz(z):
  rem=BB.reduce(delta(z))
  assert not rem,rem
 for i in notin(r):
  hz(ibudget(i))
  for j in notin(i):
   hz(lin((beta,P(Pr(i),V(i,j))),(-1,einc(j,i))))
   hz(S(R(i,j),skip(i)))
   hz(P(R(i,j),U[i]))
  for c in A:
   im=rimage(i,c)
   for y in Y:
    hz(lin((1,im.get(y,{})),(-beta,O(Pr(i),c,y))))
    hz(lin((1,im.get(y,{})),(alpha,O(N(i),c,y)),(-beta,O(R(i,r),c,y))))
 print('PASS every outgoing histogram at all c incl 0; transferred vector, invariant budget, centre',r,'rank',len(BB.by))
n0=Q(49,6)
w=Q(35,3)
g0=Q(10,21)
assert 58-(w+n0)-Q(63,2)==14*g0
assert 58-(w+n0)-Q(1,2)-3*Q(23,2)==Q(19,6)
assert (45+Q(19,6))/(45+Q(19,6)+2)==Q(289,301)
cost=58-(w+n0)-Q(1,2)-2*Q(23,2)
assert cost==Q(44,3)
massmax=Q(19,2)+cost
assert massmax==Q(145,6)
limit=1-1/massmax
assert limit==Q(139,145)<Q(289,301)
assert 42/n0**2<Q(5,7)
dmax=Q(50,3)+(1+21/n0)*(2*n0/7-2)
assert dmax==Q(125,7)
assert dmax/24+Q(3,14)==Q(23,24)<limit
tests={'G_r':Q(23,24),'D_j':Q(5,1)/Q(21,2),'X_j':Q(5,6),'D_r and Y_r':2/w+Q(2,7),
       'lambda':g0/n0+Q(2,7),'X_r':(2+(1+18/n0)*g0)/6+Q(2,7),'Y_j':(4+5*g0)/7,'E_r':Q(50,53)}
for name,val in tests.items():
 assert val<limit
 print(name,val,'<',limit)
print('PASS improved global coefficient',limit,'gap to 289/301',Q(289,301)-limit)
