exec(open('split.py').read())
from random import Random
from time import perf_counter
def it(s=2,seed=19):
    g=Random(seed); seen=set()
    for r in range(1,s+1):
        L=[(a,b,A) for a in range(-r,r+1) for b in range(-r,r+1)for A in range(1,r+1) if gcd(a,b,A)==1]
        g.shuffle(L)
        for p,q in product(L,L):
            if max(map(abs,p+q))<r:continue
            yield p+q
if __name__=='__main__':
    import sys
    t0=perf_counter()
    for s in sys.argv[1:]:
        p=D0[int(s)]
        R=[raw(p,j) for j in range(3)]
        for i,k in enumerate(it(7)):
            j=next((j for j in range(3) if good(R[j],k)),None)
            if j is not None:
                print(s,letter(p),'xyz'[j],i,k,perf_counter()-t0,flush=True)
                for x,V in R[j].items():print(x,check(*V,k,True))
                break
            if (i+1)%10000==0:print(s,'attempt',i,perf_counter()-t0,flush=True)
        else:print('none',letter(p),flush=True)
