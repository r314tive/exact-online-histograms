exec(open('cells.py').read().rsplit("if __name__",1)[0])
from math import gcd
from functools import reduce
from time import monotonic
def dot(x,r):return x[0]*r[0]+x[1]*r[1]+x[2]*r[2]
def norm(P):
 d=gcd(*P)
 return (P[0]//d,P[1]//d,P[2]//d)
def clip(P,r,sign):
 S=[];U=P[-1];a=sign*dot(U,r)
 for V in P:
  b=sign*dot(V,r)
  if (a>0>b) or (a<0<b):
   C=norm(tuple(abs(a)*v+abs(b)*u for u,v in zip(U,V)))
   if C not in S:S.append(C)
  if b>=0 and V not in S:S.append(V)
  a=b;U=V
 return S if S and all(map(max,zip(*S))) else []
def center(P):
 # geometric centroid as mean of normalized points
 d=prod(sum(p) for p in P)
 return norm(tuple(sum(v*(d//sum(p)) for p,v in zip(P,vs)) for vs in zip(*P)))
from math import prod
def covers(R,c):
 V=[dot(c,r) for r in R]
 if 0 in V or sum(v>0 for v in V)==1:return []
 return [r if v>0 else tuple(-x for x in r) for v,r in zip(V,R)]
def cost(P,R,c):
 # directed margins 
 return min(min(dot(p,r)/(sum(p)*max(map(abs,r))) for p in P) for r in R), min(dot(c,r)/max(map(abs,r)) for r in R)
def check(D,s,paths=None,limit=5000,method=0,detail=False):
 if paths is None:paths=[u[1:] for u in cells(D) if u[0]==s]
 tasks=[[(1,0,0),(0,1,0),(0,0,1)]];idx=0;sel=set()
 while tasks:
  idx+=1
  P=tasks.pop();c=center(P)
  if idx>limit:return False,idx,len(sel),c
  key=missing=None
  for e,v,rows in paths:
   R=covers(rows,c)
   if not R:continue
   j=cost(P,R,c)
   if key is None or j>key:key=j;best=R;path=e,v
   if j[0]>0:break
  if key is None:return False,idx,len(sel),c
  sel.add(path)
  if detail:print(P,c,path)
  for r in best:
   S=clip(P,r,-1)
   if S:tasks.append(S)
   P=clip(P,r,1)
 if detail:print(sorted(sel))
 return True,idx,len(sel),None
if __name__=="__main__":
 for D in (7,8,9,10,12,16,20,30,40,50,100):
  for s in ((1,1),(-1,1)):
   t=monotonic();print(D,s,check(D,s),monotonic()-t,flush=True)
