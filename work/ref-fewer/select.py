exec(open('find.py').read().split("if __name__")[0])
from math import comb
def pats(f,a,b):
    if f[-1]<0:f=[-u for u in f]
    n=len(f)-1
    def shift(a,b=1):
        return [sum(c*comb(k,j)*a**(k-j)*b**j for k,c in enumerate(f) if k>=j)for j in range(len(f))]
    def bern(a,b):
        p=shift(a,b-a)
        return [sum(c*comb(n-j,k-j)for j,c in enumerate(p) if j<=k)for k in range(n+1)]
    return all(v>=0 for v in shift(a,-1)+shift(b)+bern(a,b))
def score(k,R):
    poly=[residual_all(*V,k) for V in R.values()]
    scores=[any(pats(f,a,b) for a,b in [(-1,0),(0,1),(-1,1)]) if len(f)>3 else True for f in poly]
    return (5*sum(len(f)-1 for f in poly)+80*scores.count(False)+3*sum(map(abs,k))+max(abs(v)for f in poly for v in f)//4)
for p in D0:
    best=9999
    L=[raw(p,j)for j in range(3)]
    for i,k in enumerate(it(3)):
        for j,R in enumerate(L):
            if not good(R,k):continue
            val=score(k,R)
            if val<best:
                best=val
                print(letter(p),i,'xyz'[j],k,val, [residual_all(*V,k) for V in R.values()],flush=True)
