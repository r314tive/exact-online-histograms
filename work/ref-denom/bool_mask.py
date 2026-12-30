exec(open('bool_edges.py').read().split('if __name__')[0])
from random import Random
from math import sqrt
from itertools import product
rng=Random(123)
V=[k for k in range(32) if H(bits(k))]
E=[(3,19),(5,13),(19,23),(24,26),(22,23),(22,22)]
def vals(rs):
 lo=[(1-r)*.5 for r in rs]; hi=[1-x for x in lo]
 return {k:[(hi if v else lo)[i] for i,v in enumerate(bits(k))] for k in V}
def weighted(x,mask): return sum(1-v if w else v for w,v in zip(bits(mask),x))
def check(xs,mask,j,cap=3,detail=False):
 vertices=[k for k in V if sum(bits(k^mask))<=cap or k in E[j]]
 A,kmax=max((weighted(xs[k],mask)+(1 if j==5 and k==22 else 0),k) for k in vertices)
 S=5-A
 h=[(H(xs[k])+L(xs[k])*S,k) for k in vertices]
 neg=max((a,k) for a,k in h if H(bits(k))<0);pos=min((a,k) for a,k in h if H(bits(k))>0)
 if j==5:neg=max(neg,(H(xs[22])+L(xs[22])*(S+1),122))
 if detail: print("vertices",vertices,"S",S,"A",A,"max",kmax,"neg",neg,"pos",pos)
 return pos[0]-neg[0]
if __name__=='__main__':
 for mask in [16,19,22]:
  print('mask',mask,[(k,k^mask,sum(bits(k^mask))) for k in V],flush=True)
  for j in range(6):
   worst=-1e9
   for i in range(800):
    ran=[rng.random()*(1 if u==j else sqrt(2)) for u in range(5)]
    if i<32:ran=[v*(1 if u==j else sqrt(2)) for u,v in enumerate(bits(i))]
    xs=vals(ran)
    p=check(xs,mask,j)
    if p>worst:worst=p;wr=ran
   print(j+1,'worst',round(worst,4),list(map(lambda x:round(x,3),wr)),flush=True)
   if worst>0.00001:check(vals(wr),mask,j,detail=True)
