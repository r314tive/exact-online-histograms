exec(open('diag.py').read().split("if __name__")[0])
from itertools import product
for d in range(1,6):
 YY=[y for y in product(range(-d,d+1),repeat=5)if y[0]==d and y==max(tuple(s*v for v in y[k:]+y[:k])for s in (-1,1)for k in range(5))]
 yy=np.array([y for y in YY if min(abs(N @ np.array(y)))>1.e-6])
 print('d',d,len(yy))
 xx=[]
 for i in range(0,len(yy),1024):
  X,M,G=roots(yy[i:i+1024])
  xx.extend(yy[i:i+1024][G & (M.max(1)<-1.e8)].tolist())
 print(len(xx),sorted(xx,key=lambda y:sum(abs(z) for z in y))[:32])
 if xx:break
