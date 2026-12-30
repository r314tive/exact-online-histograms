"""Independent finite inputs for the affine construction and midpoint bound.

The 13 evaluations use a full affine basis. The subtracted chunk H cancels
algebraically. The other tests below explicitly enumerate threshold choices.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as D
from itertools import combinations, permutations,product
import runpy
if not __debug__:raise SystemExit('enable assertions')
Uroot=Path(__file__).resolve().parents[1]
I=(1,2,3,4)
A=(0,*I)
pairs=tuple(combinations(I,2))
def slopes():
    # An affine piece has two endpoint shifts and a third balancing shift.
    def shift(a,b):return next(z for z in (2,3,4) if (a in (1,z))==(b in (1,z)))
    best=[0,0];mx=my=0
    for h,k in permutations(I,2):
        p={i:int(i==h)-int(i==k) for i in I}
        for free in (2,3,4):
            for signs in product((1,-1),repeat=2):
                s={j:e*(p[1]+p[j]) for j,e in zip(sorted({2,3,4}-{free}),signs)}
                s[free]=-sum(s.values())
                def x(a,b):return p[a]+p[b]+s[shift(a,b)]
                for i,j in permutations(I,2):
                    mx=max(mx,abs(x(i,j)))
                    for mode in range(2):
                        cand={i:[0],j:[x(i,j)]}
                        for c in set(I)-{i,j}:
                            v,=set(I)-{i,j,c}
                            tri=sorted(set(I)-{c})
                            fwd=tri[(tri.index(i)+1)%3]==j
                            l=[0,x(i,j)-2*p[i],2*p[j]-x(j,v)]
                            r=[x(i,j),2*p[j],-x(i,c)]
                            if mode:
                                assert all((a+b)%2==0 for a,b in product(l,r))
                                cand[c]={(a+b)//2 for a,b in product(l,r)}
                            else:cand[c]=l if fwd else r
                        for Y in product(*cand.values()):
                            my=max(my,*map(abs,Y))
                            M=max(abs(4*y-sum(Y)) for y in Y)
                            best[mode]=max(best[mode],M)
    print('Upper bounds on |dx|, |dy|, |4dy - sum dy| (first endpoint, midpoint):',mx,my,best)
    assert (mx,my,best)==(2,4,[10,8])

def midpoint(p,x,z):
    # z is in the physical, unscaled units of the paper.
    def edge(i,j):return x[tuple(sorted((i,j)))]
    y={}
    for i,j in permutations(I,2):
        y[i,i,j]=D()
        y[i,j,j]=edge(i,j)
        for c in set(I)-{i,j}:
            k,=set(I)-{i,j,c}
            lo=max(z[i,c,j],edge(i,j)-2*p[i-1]+z[k,c,i],2*p[j-1]-edge(j,k)+z[j,c,k])
            hi=min(edge(i,j)-z[j,c,i],2*p[j-1]-z[k,c,j],1-edge(i,c)-z[i,c,k])
            assert lo<=hi
            y[i,c,j]=(lo+hi)/2
    assert all(y[t]>=v for t,v in z.items())
    return y

def distance(a,b):
    return max(sum(abs(a[d,v]-b[d,v]) for d,v in set(a)|set(b) if d==c)/2 for c in range(5))
def qbound(ns):
    def signature(row):return Counter(dict(ns['bare'](row)))
    slopes_q=[]
    for i in I:
        for j in (1,2):
            h=ns['k'](i)+j
            sig={q:signature(ns['split'](h,0,q)) for q in I}
            slopes_q.append(max(distance(sig[r],sig[t]) for r,t in combinations(I,2)))
    print('q Lipschitz coefficients from eight laws:',*slopes_q)
    assert max(slopes_q)==D(16,65)

def span_check(env,model,ns):
    bar,unit,edge,rest=map(env.get,('bar','unit','e','rest'))
    def yfun(p,axis=0):
        epsilon=D(1,32)
        s={e:D() for e in pairs}
        if axis in (1,2):
            for j,t in ((axis+1,epsilon),(4,-epsilon)):
                s[1,j]=s[rest(1,j)]=t
        x={e:s[e]+sum(p[i-1] for i in e) for e in pairs}
        y={(i,c,j):D() for i,c in product(I,I) for j in rest(i)}
        for c in I:
            a,b,d=rest(c)
            u={a:epsilon*int(axis==2+c)}
            u[b]=u[a]+s[edge(a,b)]
            u[d]=u[b]+s[edge(b,d)]
            for i,j in ((a,b),(b,d),(d,a)):
                y[i,c,c]=x[edge(i,c)]
                y[i,c,j]=p[j-1]+u[j]
                y[j,c,i]=p[i-1]-u[i]
        env['check_orientation'](p,x,y)
        return y
    yc=yfun(bar)
    basis=[(bar,unit(1),yfun(bar,i)) for i in range(7)]
    for i in range(3):
        p=list(bar);p[i]+=D(1,32);p[-1]-=D(1,32)
        basis.append((tuple(p),unit(1),yfun(p)))
        basis.append((bar,unit(i+2),yc))
    assert len(basis)==13
    total=0
    for G in (r for n in range(5) for r in combinations(I,n)):
        # Threshold z=yc/4 at the shared indices, encoded at scale 4.
        doc={'p':{'group':env['name'](G),'fixed':'',
              'solution':[str(yc[i,c,j]) for i in G for c in rest(i) for j in rest(i,c)]}}
        H,sym,pi=ns['constants'](doc)
        refs=None
        for p,q,y in basis:
            labs,tr=ns['make'](y,q,H,sym,pi)
            if refs is None: refs=tr
            assert tr==refs
            model['check'](labs,tr,dict(zip(I,p)),q.index(1)+1)
            total+=1
        print('PASS 13-point affine basis at G',G,'width',len(labs),'permutation',pi,flush=True)
    print('PASS',total,'exact evaluations, 1070 groups each, joint laws and cost profile')

def family_check(env,model,ns):
    from itertools import combinations as choose
    bar,unit,edge,rest=map(env.get,('bar','unit','e','rest'))
    def point(*vec):return tuple(D(a,sum(vec)) for a in vec)
    edgept=lambda n:point(n,16-n,0,0)
    v=unit(2)
    cases=[(0,[bar,bar]),(6,[v,edgept(6)]),(8,[v,edgept(7)]),
        (8,[v,edgept(12)]),(11,[v,edgept(14)]),(12,[v,edgept(15)]),
        (10,[point(9,9,1,1),point(1,1,9,9)]),
        (9,[point(0,4,1,0),point(0,3,0,2),point(2,1,1,1)])]
    ntests=0
    for expected,P in cases:
        candidates=[]
        stats=env['summary'](P)
        for levels in product((0,1,4),repeat=4):
            G=tuple(i for i in I if levels[i-1])
            F=tuple(i for i in I if levels[i-1]==4)
            keys,tags,rows=env['system'](*stats,G,F)
            sol,neg=env['feasible'](len(keys),rows)
            ntests+=1
            if sol is None:continue
            low,high,z=env['unroll'](G,keys,sol,F)
            assert all(sum(z[i,c,j] for j in rest(i))==levels[i-1] for i in G for c in rest(i))
            for p in P:
                x,y=env['orient'](p,low,high,z)
                env['check_orientation'](p,x,y)
                assert y==midpoint(p,x,{key:val/4 for key,val in z.items()})
            candidates.append(sum({0:3,1:2,4:0}[r] for r in levels))
        assert min(candidates)==expected
        profiles=list(zip(P,[bar]+[point(2,5,7,9)]*(len(P)-1)))
        doc=env['certificate'](profiles)
        actual,family=env['check'](profiles,doc)
        assert actual==expected+8
        H,sym,pi=ns['constants'](doc)
        fixed=None
        changes=set()
        def tv(p,q):return sum(abs(x-y)for x,y in zip(p,q))/2
        for (p,q),(_,y) in zip(profiles,family):
            laws,tr=ns['make'](y,q,H,sym,pi)
            sig={i:Counter(dict(ns['bare'](s))) for i,s in laws.items()}
            if fixed is None:
                fixed=tr; ref=sig; p0,q0=p,q
            assert tr==fixed
            for i,h in sig.items():
                if ref[i]==h:continue
                changes.add(i)
                for c in A:
                    dist=sum(abs(h[d,v]-ref[i][d,v]) for d,v in set(h)|set(ref[i]) if d==c)/2
                    assert dist<=max(D(8,9)*tv(p,p0),D(16,65)*tv(q,q0))
        assert len(changes)==actual
        print('PASS p-price',expected,'with q',actual,'width',len(laws),'feasible levels',len(candidates),flush=True)
    print('PASS',ntests,'threshold vectors incl frozen rows; output distances and shared transitions')

if __name__=='__main__':
    ns=runpy.run_path(str(Uroot/'variation'/'machines.py'))
    env,model=ns['env'],ns['model']
    slopes()
    qbound(ns)
    span_check(env,model,ns)
    family_check(env,model,ns)
