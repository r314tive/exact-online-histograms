from math import comb, factorial
from fractions import Fraction as F
from collections import Counter
from itertools import combinations as choose, product
def histograms(k,m):
    if k==1:
        yield (m,)
    else:
        for i in range(m+1):
            for rest in histograms(k-1,m-i): yield (i,)+rest
def add(h,*aa):
    h=list(h)
    for a in aa: h[a]+=1
    return tuple(h)
def sub(h,*aa):
    h=list(h)
    for a in aa: h[a]-=1
    return tuple(h)
def prior(h,slots):
    # count ordinary subset coordinates grouped by the prescribed suffix positions
    seq=[i for i,n in enumerate(h) for _ in range(n)]
    ans=Counter()
    for typ,m in [('s',K),('p',K-1)]:
        for chosen in choose(seq,m-len(slots)):
            ans[typ,add((0,)*K,*chosen,*slots)]+=1
    return ans
def turn(h):
    x=1
    for v in h: x*=v
    return x
def val(h,v):
    return turn(comb(t,n) for t,n in zip(h,v))
def scale(c,w):
    if not w: return Counter()
    return Counter({k:v*F(w)/sum(c.values()) for k,v in c.items()})
def check(h,a,b,target=None):
    rows=[Counter() for _ in I]
    A=Counter()
    def ordinary(c): A.update(c)
    def flex(obs,d,tgt=None,which=0):
        for c in I:
            allowed=[g for g in I if g not in (obs,c)]
            for g in allowed:
                if tgt is not None and c==obs:
                    other=3-g-obs
                    get=(lambda k:tgt[obs,k]) if which==0 else (lambda k:tgt[k,obs])
                    frac=get(other)/sum(get(j) for j in I if j!=obs)
                else: frac=F(1,len(allowed))
                rows[c][U[g]]+=d*frac
    if h==u:
        A['s',u]+=4
        flex(None,K-1)
        for side,j in enumerate((a,b)):
            c=Counter()
            for i in I:
                if i!=j: c['s',sub(add(u,j),i)]+=1
            for i,l in choose([i for i in I if i!=j],2):
                c['p',sub(add(u,j),i,l)]+=1
            ordinary(scale(c,M-d))
            flex(j,d,target,side)
        mass=K+3+2*M
    else:
        missing=[i for i in I if h[i]==0]
        G0,G1,G2=prior(h,()),prior(h,(a,)),prior(h,(b,))
        old=G1.copy()
        for v in U:
            for g in (G0,G1,G2): g.pop(('p',v),None)
        assert sum(G0.values())>=p and sum(G2.values())>=X
        ordinary(scale(G0,p))
        ordinary(scale(G2,X))
        unused=scale(G0,sum(G0.values())-p)
        if len(missing)>=2:
            for v in U:
                if old['p',v]>0: G1['p',v]=min(2,old['p',v])
            G1.update(unused)
            assert sum(G1.values())>=2*X
            ordinary(scale(G1,2*X))
        elif a!=missing[0]:
            assert sum(old.values())>=2*X
            ordinary(scale(old,2*X))
        else:
            j=h.index(2)
            G1.update(unused)
            G1['s',u]+=2
            allmass=sum(G1.values())+K-1
            mult=(W-d)/allmass
            assert 0<=mult<=1 and (K>6 or mult==1)
            ordinary(scale(G1,sum(G1.values())*mult))
            flex(None,(K-1)*mult)
            flex(j,d)
            if perturb and K==7 and a==0 and j==1:
                assert rows[0][U[2]]==rows[0][U[3]]==F(80,83)
                rows[0][U[2]]-=F(1,83)
                rows[0][U[3]]+=F(1,83)
        mass=p+X+(W if missing==[a] else 2*X)
    z=add(h,a,b)
    phi=min(val(z,v) for v in U)
    assert all(sum(A.values())+sum(row.values())==mass<=D for row in rows)
    for (mode,v),cnt in A.items():
        assert cnt<=val(z,v)+phi*(mode=='s' and v==u)
    loss=0
    for g,v in enumerate(U):
        oracle=val(z,v)-phi
        residual=min(val(z,v)-phi*(g==c)-A['p',v]-rows[c][v] for c in I)
        assert residual>=0
        loss+=oracle-residual-A['p',v]
    exact=F(K-1,K-2)*d*(add(h,a)==add(u,b))*(1+(h==u))
    if K==3 and h==u and a!=b: exact=target[a,b]
    assert exact==loss,(h,a,b,loss,exact)
    return F(loss)/D
def prof(i,A,B):
    t={}
    for j in I:
        a,b=(j+1)%3,(j+2)%3
        t[a,b]=A if i==j else 1-B
        t[b,a]=B if i==j else 1-A
    return t
perturb=False
for K in (3,4,5,6,7):
    u=(1,)*K
    I=range(K)
    U=tuple(sub(u,i) for i in I)
    p=F(K+3,3)
    X=F(K*(K+3),6)
    W=(K+1)*p
    D=comb(K+3,K)
    M=(K-1)*p
    d=F((K-1)*max(0,6-K),6)
    tlist=([prof(0,F(1),F(0)),prof(0,F(0),F(1)),prof(0,F(1,2),F(1,2))]+
        [prof(i,F(0),F(0)) for i in I]+[prof(i,F(1,5),F(1,3)) for i in I]) if K==3 else [None]
    n=0
    for it,t in enumerate(tlist):
        total=F()
        for h in (histograms(K,K) if K<6 else [u,add(sub(u,0),1),add(sub(u,0,1),2,3),add(sub(u,0,1),2,2),(K,)+(0,)*(K-1)]):
            weight=F(factorial(K),turn(factorial(v) for v in h))
            for a,b in product(I,repeat=2):
                if it>0 and h!=u: continue
                total+=weight*check(h,a,b,t)
                n+=1
        if it==0 and K<6:
            assert total/K**(K+2)=={3:F(7,270),4:F(9,2560),5:F(32,65625)}[K]
            print('uniform',K,total/K**(K+2))
    print(K,n,'profiles tested',len(tlist))
perturb=True
for b in I: assert check(add(sub(u,0),1),0,b)==0
print("K=7 asymmetric pool: zero loss for all b")
