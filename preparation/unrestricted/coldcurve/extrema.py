"""One-index closed test versus integer enumeration and direct flow construction.
Also checks the finite witnesses and strict convex separation data.
All data here are synthetic. Standard library only, no project imports.
"""
from fractions import Fraction as F
import itertools as it
import random,sys,os,platform,math
from collections import Counter
if not __debug__:raise RuntimeError('Enable assertions')
print(platform.platform(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
I=tuple(range(4))
rest=lambda *args: tuple(t for t in I if t not in args)
pairs=list(it.combinations(I,2))
def choose(bounds,total):
    assert all(x<=y for x,y in bounds.values())
    out={i:x for i,(x,y) in bounds.items()}
    spare=total-sum(out.values())
    assert spare>=0
    for i,(x,y) in bounds.items():
        step=min(y-x,spare)
        out[i]+=step;spare-=step
    assert spare==0
    return out

# h is the unit for 4z, hence rows p8 are probabilities times 8h and sum to 8h.
# h and all coordinates are even throughout this test.
def closed(P,i,h):
    J=rest(i)
    u=[min(p[j]for p in P)for j in I]
    w=[8*h-max(p[j]for p in P)for j in I]
    A={j:max(0,h-sum(u[t] for t in rest(i,j))) for j in J}
    B={j:min(h,min(p[i]+p[j]for p in P)) for j in J}
    C={j:max(0,h-u[j])for j in J}
    top= min(sum(B.values()),sum(w[j]for j in J)//2)
    bot= max(h,3*h-w[i],sum(A.values()),sum(C.values())//2)
    for j in J:
        a,b=rest(i,j)
        if max(A[j]-B[j],C[j]-w[j],A[a]+A[b]-w[j],C[j]-B[a]-B[b])>0:return None
        bot=max(bot,A[j]+C[j],C[a]+C[b]-B[j])
        top=min(top,B[j]+w[j],w[a]+w[b]-A[j])
    if top<bot:return None
    K=bot
    return choose({j:(max(A[j],K-w[j]),min(B[j],K-C[j]))for j in J},K)

def try_direct(P,i,h,L,build=False):
    # Avoid the projected inequalities. Only use the two-coordinate off-root
    # capacity and the actual pointwise star/triangle constraints.
    J=rest(i)
    cap={j:min(L[j],*(p[j] for p in P))for j in J}
    for c in J:
        a,b=rest(i,c)
        if cap[a]+cap[b] < h-L[c]:return False
    for p in P:
        xstar={j:(max(L[j],p[i]+p[j]-4*h),min(3*h+L[j],p[i]+p[j]))for j in J}
        target=4*h+p[i]
        if any(lo>hi for lo,hi in xstar.values()):return False
        if not (sum(a for a,b in xstar.values())<=target<=sum(b for a,b in xstar.values())):return False
        if not build:continue
        X={}
        for j,t in choose(xstar,target).items():
            X[i,j]=X[j,i]=t
            a,b=rest(i,j)
            X[a,b]=X[b,a]=t+4*h-p[i]-p[j]
        assert len(X)==12 and min(X.values())>=0 and max(X.values())<=4*h
        assert all(sum(X[r,j]for j in rest(r))==4*h+p[r]for r in I)
        for c in I:
            Z=Counter()
            if c!=i:
                Z[i,c]=L[c]
                for j,t in choose({j:(0,cap[j])for j in rest(i,c)},h-L[c]).items():Z[i,j]=t
                assert sum(Z.values())==h
            Y=Counter({(r,c):X[r,c] for r in rest(c)})
            a,b,d=rest(c)
            cyc={(a,b):0,(b,d):4*h-X[b,c]-X[a,b],(d,a):X[d,a]+X[a,c]-4*h}
            z=max(Z[r,j]-q for (r,j),q in cyc.items())
            for (r,j),q in cyc.items():
                Y[r,j]=z+q
                Y[j,r]=X[r,j]-Y[r,j]
            assert all(Y[r,j]>=Z[r,j] and Y[r,j]+Y[j,r]==X[r,j]for r,j in X)
            assert all(sum(Y[r,j]for j in rest(r))==4*h*int(r!=c) for r in I)
    return True

def grid(P,i,h):
    # For p in the 1/16 grid we have h=4 and test all 125 triples.
    # After direct max/min expansion normals are signed subset indicators
    # (uniform sign in each row). Any three independent ones have |det|<=2.
    # Even RHS therefore suffice for the integer scan.
    J=rest(i)
    for vals in it.product(range(h+1),repeat=3):
        L=dict(zip(J,vals))
        if try_direct(P,i,h,L):return True
    return False

def verify(P,h,exhaustive=False):
    assert h%2==0 and all(sum(p)==8*h and min(p)>=0 and all(not x%2 for x in p)for p in P)
    W=sum(8*h-max(p[j]for p in P)for j in I)
    ok=[]
    for i in I:
        L=closed(P,i,h)
        if exhaustive:assert (L is not None)==grid(P,i,h),(P,i,L)
        if L is not None:
            ok.append(i)
            assert try_direct(P,i,h,L,True)
    if W==4*h:
        assert ok==[i for i in I if max(p[i] for p in P)==6*h and sum(min(p[j]for p in P)for j in rest(i))==h]
    assert F(W,8*h)>=[0,F(1,2),F(9,16),F(7,12),F(3,5)][len(ok)]
    return ok,F(W,8*h)

def peak(v,total):
    return [tuple(x+(total-sum(v))*int(i==j) for i,x in enumerate(v)) for j in I]
def lift(P,n):
    # h=2n, all p8 coordinates have a common factor of sixteen.
    return [tuple(16*x for x in p)for p in P],2*n
families=[([(18,2,2,2),(0,22,1,1),(0,1,22,1),(0,1,1,22)],24,[1,1,1],3),
          (peak((0,0,3,3),32),32,[0,3,3],4),
          (peak((1,1,1,4),36),36,[1,1,3],3),
          (peak((1,1,1,1),20),20,[3,3,3],5)]
for m,(P0,n,v,d)in enumerate(families,1):
    P,h=lift(P0,n)
    L={j:v[j-1]*h//d for j in rest(0)}
    assert all(L[j]*d==v[j-1]*h for j in L)
    assert try_direct(P,0,h,L,True)
    ok,theta=verify(P,h)
    assert ok==list(range(m)) and theta==[None,F(1,2),F(9,16),F(7,12),F(3,5)][m]
    print('PASS separate thresholds',m,'theta',theta,'L',*(F(x,h)for x in L.values()))
    for r in (F(1,10**18),F(1,39),F(1,3)):
        for toward_center in [True,False]:
            a,b=r.numerator,r.denominator
            S=[tuple((b-a)*t+a*(2*h if toward_center else 8*h*int(j==c)) for j,t in enumerate(p))for c,p in enumerate(P)]
            ok,th=verify(S,h*b)
            assert th==(1-r)*theta+3*r*toward_center
            assert len(ok)>=m if toward_center else len(ok)<m
print('PASS exact offsets down to 1e-18 at all four thresholds')
assert verify(*lift(peak((1,1,1,1),16),16))==(list(I),F(3,4))
assert verify(*lift(peak((1,1,1,1),24),24))==([],F(1,2))
rng=random.Random(30122026)
grids=[]
for a in it.combinations_with_replacement(range(17),4):
    if sum(a)<=16:grids.append(peak(a,16))
for case in range(400):
    P=[]
    for j in range(4 if case%3 else rng.randrange(1,9)):
        x=sorted([0,16]+[rng.randint(0,16) for _ in range(3)])
        p=[s-t for t,s in zip(x,x[1:])]
        if case%3:
            p=[0]*4
            for _ in range(rng.randint(0,6)):p[rng.randrange(4)]+=1
            p[j]+=16-sum(p)
        P.append(p)
    grids.append(P)
stat=Counter()
for S in grids:
    ok,theta=verify([tuple(2*x for x in p)for p in S],4,True)
    stat[len(ok)]+=1
print('PASS closed versus direct on',len(grids),'families and',4*len(grids),'indices',dict(sorted(stat.items())))
dets=[]
for a,b,c in it.product(it.product((0,1),repeat=3),repeat=3):
    dets.append(abs(sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))))
assert max(dets)==2
print('PASS max |det| of 512 binary 3x3 matrices',max(dets))
# Sharp witnesses. Work in units of 1/60.
p0=(15,15,15,15)
e1=(60,0,0,0)
e2=(0,60,0,0)
Z=lambda j:tuple(20*int(i!=j-1) for i in I)
A=lambda a,b:tuple(6 if i+1 in (a,b)else 24 for i in I)
def bad(P):
    return {(i+1,j+1) for i,j in pairs if min(p[i]+p[j] for p in P)+sum(min(p[k]for p in P)for k in rest(i,j))<15}
def curve(P,flags):
    g=4-len(set().union(*bad(P)))
    b=12-g
    return tuple((max(b,202-N) if len(set(P))>1 else 0)+8*(len(set(flags))>1)for N in range(190,196))
shapes=[(8,[e1,(45,15,0,0)],set()),
        (10,[(0,0,30,30),Z(3),Z(4)],{(1,2)}),
        (11,[A(1,2),A(1,3),Z(2),Z(3),Z(4)],{(1,2),(1,3)}),
        (12,[A(1,2),A(3,4),Z(1),Z(2),Z(3),Z(4)],{(1,2),(3,4)})]
for b,base,E in shapes:
    for mode in ('fixed','varying','joint-hull vertices'):
        P=base+[p0] if mode=='varying' and b!=8 else base
        flags=[0]*(len(P)-1)+[int(mode!='fixed')]
        assert bad(P)==E
        target=curve(P,flags)
        assert target[-1]==b+8*(mode!='fixed')
        smallest=[len(P)]*6
        for n in range(1,len(P)+1):
            for idx in it.combinations(range(len(P)),n):
                costs=curve([P[t]for t in idx],[flags[t]for t in idx])
                assert (costs==target)==(n==len(P))
                for N,v in enumerate(costs):
                    assert v<=target[N]
                    if v==target[N]:smallest[N]=min(smallest[N],n)
        assert smallest==[2 if b<=202-N else len(P) for N in range(190,196)]
        print('PASS finite witnesses',b,mode,'curve',target,'witnesses at N=190..195',*smallest)
    if b==10:
        for p in base:
            assert min(a+b0 for a,b0 in it.combinations((p[0]+p[1],p[2],p[3]),2))>=20
    if b>=11:
        for i,j in E:
            assert sorted(p[i-1]+p[j-1] for p in base)[0]==12
            assert sorted(p[i-1]+p[j-1] for p in base)[1]>=20
            for k in rest(i-1,j-1):
                assert sorted(p[k] for p in base)[0]==0 and sorted(p[k]for p in base)[1]>=6
assert F(20-15,20-12)==F(5,8) and F(15-12,6)==F(1,2)
print('PASS separation data for convex examples, including exact strict coefficient thresholds')
