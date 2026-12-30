from math import comb
from itertools import product
from collections import Counter
def cells(D,kind='cyc'):
 M=D-2 if kind=='cyc' else D-1
 for e in (1,-1):
  for i,j in product(range(int(e<0),M+int(e<0)),repeat=2):
   k=D-e-i-j
   if not 0<=k<=M or not 0<=k+e<=M: continue
   v=(i,j,k); s=((-1)**(i+j),(-1)**(i+k))
   rows=[]
   for ix in range(3):
    p=tuple(c+e*(h==ix) for h,c in enumerate(v))
    q=p[1:]+p[:1] if kind=='cyc' else (1,1,1)
    if 0 in q:
     row=tuple((1 if h==ix else -1) * int(b==0) for h,b in enumerate(q))
    else:
     row=tuple((1 if h==ix else -1)*comb(M,c)*q[(h+1)%3]*q[(h+2)%3] for h,c in enumerate(p))
    rows.append(row)
   yield s,e,v,rows
def checks(D,kind='cyc',A=24):
 out=[]
 for s in ((1,1),(-1,1)):
  paths=[u[1:] for u in cells(D,kind) if u[0]==s]
  miss=[]
  for a,b,c in product(range(1,A+1),repeat=3):
   if max(a,b,c)!=A: continue
   good=False
   for e,v,rows in paths:
    L=[x*a+y*b+z*c for x,y,z in rows]
    if 0 in L: continue
    if sum(u>0 for u in L)!=1:
     good=True;break
   if not good:miss.append((a,b,c))
  out.append([s,len(paths),len(miss),miss[:3]])
 return out
if __name__=='__main__':
 for D in range(4,26):
  for kind in (('cyc','pure') if D%2 else ('cyc',)):
   print(D,kind,*checks(D,kind))
