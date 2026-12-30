exec(open('kernel.py').read().split("if __name__")[0])
def normalize(q):
    d=gcd(*q)
    if not d:return tuple(q)
    if next(u for u in q if u)<0:d=-d
    return tuple(u//d for u in q)
def wedge3(a,b):
    return [a[i-2]*b[i-1]-a[i-1]*b[i-2]for i in range(3)]
def prodot(a,b):return sum(u*v for u,v in zip(a,b))
def plane(A,B,C):
    return normalize([(-1)**i *prodot(a,wedge3(b,c))for i in range(4) for a,b,c in [[p[:i]+p[i+1:]for p in (A,B,C)]]])
def plus(a,b,t=1,s=1):return tuple(t*x+s*y for x,y in zip(a,b))
def meet(A,B,C,D):
    if prodot(plane(A,B,C),D):return None
    for j in range(4):
        R=[int(i==j) for i in range(4)]
        h=plane(A,B,R)
        if prodot(C,h) or prodot(D,h):return normalize(plus(C,D,prodot(D,h),-prodot(C,h)))
def projection(p,A=None):
    if A is None:A=Q0
    j=next(i for i,v in enumerate(p) if v)
    return [normalize(tuple(x*p[j]-p[i]*a[j]for i,x in enumerate(a) if i!=j))for a in A]
def rotate_mask(b):
    return sum(1<<Drot[i] for i in bits(b))
def minrep(m):
    r=rotate_mask(m);return m==min(m,r,rotate_mask(r))
def bits(n):
    while n:
        x=n&-n;yield x.bit_length()-1;n^=x
def mask(i):return sum(1<<j for j in i)
def group(P):
    return {p:mask(i for i,q in enumerate(P)if q==p) for p in set(P) if any(p)}
Q0=[P[i]+(1,)for i in S]
Drot=[Q0.index((y,z,x,w)) for x,y,z,w in Q0]
FULL=2**16-1
planes={plane(*t) for t in combinations(Q0,3)}-{(0,0,0,0)}
planemarks={mask(i for i,q in enumerate(Q0) if not prodot(q,h))for h in planes}
planes5=[i for i in planemarks if i.bit_count()>=5]
indep4={mask(t) for t in combinations(range(16),4) if prodot(Q0[t[-1]],plane(*(Q0[i]for i in t[:3])))}
def byplane(m):
    for pi in planes5:
        r=m&~pi
        if r.bit_count()<=3 or r in indep4:return True
    return False
def centers():
    X={normalize(v)for v in Q0}
    for a,b,c,d in combinations(Q0,4):
        for t in [meet(a,b,c,d),meet(a,c,b,d),meet(a,d,b,c)]:
            if t:X.add(t)
    return X
def line(x,y,z):
    return prodot(x,wedge3(y,z))==0
def conicrank(Y):
    return len(rref([[x*x,y*y,z*z,x*y,y*z,z*x]for x,y,z in Y])[1])
def suitable(Y):
    return not any(all(line(x,y,w) for w in (z,t)) for x,y,z,t in combinations(Y,4)) and (len(Y)<7 or all(conicrank(t)==6 for t in combinations(Y,7)))
def prefilter(X):
    D=[]
    for p in X:
        Y=group(projection(p))
        if len(Y)>=15:continue
        L=[Y[q]for q in Y]
        E=[tuple(Y[q]for q in t)for t in combinations(Y,4)if all(line(t[0],t[1],w) for w in t[2:])]
        D.append((p,L,E))
    return sorted(D,key=lambda x:len(x[1]))
if __name__=='__main__':
    print('plane sizes',Counter(m.bit_count()for m in planemarks))
    C=prefilter(centers());print('centers',len(C),Counter(len(L)for p,L,E in C))
    for n in range(15,9,-1):
        reps=[m for t in combinations(range(16),n) for m in [mask(t)] if minrep(m)]
        O=[m for m in reps if not byplane(m)]
        R=Counter()
        for m in O:
            c=min((sum(1 for l in L if l&m) for p,L,E in C if sum(1 for l in L if l&m)<=8 and not any(all(l&m for l in a)for a in E)), default=99)
            R[c]+=1
        print(n,len(reps),len(O),R,flush=True)
