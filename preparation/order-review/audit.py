"""Small independent rational checks for ORDER-1. Run with python3 -IB audit.py."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from random import Random

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def proj(rows):
    # Return projection onto RIGHT kernel by eliminating row-space vectors.
    n=len(rows[0])
    basis=[]
    for row in rows:
        a=list(map(Q,row))
        for v in basis:
            t=dot(a,v)/dot(v,v)
            a=[x-t*y for x,y in zip(a,v)]
        if any(a):
            basis.append(a)
    return [[int(i==j)-sum((v[i]*v[j]/dot(v,v) for v in basis),Q(0))
            for j in range(n)] for i in range(n)],len(basis)

def algebra(k):
    rng=Random(70812+k)
    I=range(k)
    a=Q(k-1,2)
    tested=singular=0
    for r in range(k+1):
        for trial in range(24):
            p=[Q(rng.randrange(1,7)) for _ in I]
            if trial%3==0:
                p[trial%k]=0
                singular+=1
            p=[x/sum(p) for x in p]
            u,v=[[[rng.randrange(-5,6) for _ in range(r)] for _ in I] for _ in range(2)]
            m=[[Q(dot(u[i],v[j]),7) for j in I] for i in I]
            z=[[p[i]*p[j]*m[i][j] for j in I] for i in I]
            H,rank=proj(z)
            assert rank<=r
            diag=sum(H[i][i]*p[i]**2 for i in I)
            trace=bnd=cost=Q(0)
            for i,j in product(I,repeat=2):
                assert dot(z[i],H[j])==0
                assert (0<=H[i][j]<=1 if i==j else abs(H[i][j])<=Q(1,2))
                gap=m[i][j]-int(i==j)
                both=Q(rng.randrange(4),5)
                x,y=both+max(0,gap),both+max(0,-gap)
                wt=p[i]*p[j]
                trace+=H[j][i]*wt*(y-x)
                bnd+=wt*(y+x/2)
                cost+=wt*(x+a*y)
            assert sum(sorted(x*x for x in p)[:k-r])<=diag==trace<=bnd<=cost/a
            tested+=1
    print('K',k,'weighted projector matrices',tested,'singular W',singular)

def run(k):
    I=range(k)
    u=tuple(I)
    U=tuple(tuple(i for i in I if i!=g) for g in I)
    D=comb(k+3,3)
    d=Q((k-1)*(6-k),6)
    q=d*(k-1)/(k-2) # q is in D-units throughout
    alpha=Q(k-1,2)
    append=lambda w,*v:tuple(sorted(w+v))
    def scaled(row,t):
        return {key:v*t for key,v in row.items() if v and t}
    def add(row,sub,t=1):
        for key,v in sub.items():
            row[key]=row.get(key,0)+t*v
            if row[key]==0:
                del row[key]
    @lru_cache(None)
    def oracle(z):
        # Directly enumerate K-subsets of the ordered positions after appending c.
        full=[Counter(combinations(append(z,c),k)) for c in I]
        S={y:min(row.get(y,0) for row in full) for y in full[0]}
        S={y:v for y,v in S.items() if v}
        reads=[]
        for c,row in enumerate(full):
            old={}
            for y,v in row.items():
                m=v-S.get(y,0)
                if m:
                    w=list(y)
                    w.remove(c)
                    old[tuple(w)]=m
            reads.append(old)
        return S,reads,common(reads)
    def common(reads):
        return {w:m for w in reads[0] if (m:=min(r.get(w,0) for r in reads))}
    def res_step(states,z,c,t):
        # Weights on the reservoir before the step in L_(t-1) units.
        S,R,prep=Counter(),Counter(),Counter()
        after=Counter()
        for (r,mask),m in states.items():
            skip=t+int(r==u)
            S[r]+=m*skip
            after[r,mask+(None,)]+=m*skip
            for i,g in enumerate(r):
                if r==u and g==c:
                    continue
                old=r[:i]+r[i+1:]
                R[old]+=m
                if r!=u:
                    prep[old]+=m
                after[append(old,c),mask+(c,)]+=m
        os,orr,op=oracle(z)
        assert S==scaled(os,factorial(t)) and R==scaled(orr[c],factorial(t))
        assert prep==scaled(op,factorial(t))
        return after
    @lru_cache(None)
    def ordinary(h,v,keep):
        # G_0 if v is None, otherwise G_v. Keys of size k are skips.
        take=() if v is None else (v,)
        group=Counter()
        for l in (k,k-1):
            for old in combinations(h,l-len(take)):
                w=append(old,*take)
                if w not in U or keep=='all':
                    group[w]+=1
                elif keep=='two' and group[w]<2:
                    group[w]+=1
        return group
    @lru_cache(None)
    def partial(h,x,y):
        # Independent of each letter masked by None. Rows unnormalized in D-units.
        v=x if x is not None else y
        part=Counter()
        flex=[{} for _ in I]
        if h==u:
            if v is None:
                part[u]=4
                flex=[{U[g]:1 for g in I if g!=c} for c in I]
            else:
                for l in (k,k-1):
                    for other in combinations(U[v],l-2):
                        part[append(other,v,v)]=1
                flex=[{U[g]:d/(k-len({v,c})) for g in I if g not in (v,c)}
                      for c in I]
        else:
            p=Q(k+3,3)
            X=Q(k*(k+3),6)
            G0=ordinary(h,None,'none')
            lo=scaled(G0,p/sum(G0.values()))
            rest=scaled(G0,1-p/sum(G0.values()))
            if v is None:
                part=lo
            elif x is None:
                G=ordinary(h,v,'none')
                part=scaled(G,X/sum(G.values()))
            elif len(set(h))<=k-2:
                G=dict(ordinary(h,v,'two'))
                add(G,rest)
                part=scaled(G,2*X/sum(G.values()))
            elif v in h:
                G=ordinary(h,v,'all')
                part=scaled(G,2*X/sum(G.values()))
            else:
                j=next(g for g in I if h.count(g)==2)
                G=dict(ordinary(h,v,'none'))
                add(G,rest)
                add(G,{u:2})
                part=G
                for c in I:
                    flex[c]={U[g]:1+(d/(k-len({j,c})) if g!=j else 0)
                             for g in I if g!=c}
        S={y:v for y,v in part.items() if len(y)==k}
        P={w:v for w,v in part.items() if len(w)==k-1}
        for row in flex:
            add(row,P)
        assert common(flex)==P
        mass=sum(S.values())+sum(flex[0].values())
        assert all(sum(S.values())+sum(row.values())==mass for row in flex)
        return S,flex,P,mass
    base={}
    rotations=Counter()
    def rotate(tag,j,g,l,T,S,reads,pre):
        # Total amount T, two separate successor states of mass T/2 each.
        t=T/2
        w,v=U[g],U[l]
        assert w!=v and min(pre[w],pre[v])>=t
        removed={w:t,v:t}
        new=[r.copy() for r in reads]
        for r in new:
            add(r,removed,-1)
            assert all(x>0 for x in r.values())
        pr=pre.copy()
        add(pr,removed,-1)
        assert pr==common(new)
        twin1=[{w if c==j else v:t} for c in I]
        twin2=[{v if c==j else w:t} for c in I]
        assert common(twin1)==common(twin2)=={}
        assert sum(pre.values())-sum(pr.values())==T
        for c in I:
            assert sum(twin1[c].values())==sum(twin2[c].values())==t
            assert sum(S.values())+sum(new[c].values())>0
            combined=new[c].copy()
            add(combined,twin1[c])
            add(combined,twin2[c])
            assert combined==reads[c]
        rotations[tag]+=1
    for h in combinations_with_replacement(I,k):
        for a in I:
            st=res_step({(h,()):1},h,a,1)
            w=append(h,a)
            for b in I:
                z=append(w,b)
                st2=res_step(st,w,b,2)
                masses=Counter()
                for (_,mask),m in st2.items():
                    masses[mask]+=Q(m*(k+3),6)
                os,orr,op=oracle(z)
                S=os.copy()
                reads=[r.copy() for r in orr]
                pre=0
                for x,y in [(None,None),(None,b),(a,None)]:
                    s,rr,p,m=partial(h,x,y)
                    assert masses[x,y]==m
                    pre+=sum(p.values())
                    add(S,s,-1)
                    for c in I:
                        add(reads[c],rr[c],-1)
                assert all(x>0 for x in S.values())
                assert all(all(x>0 for x in r.values()) for r in reads)
                assert all(sum(S.values())+sum(r.values())==masses[a,b] for r in reads)
                fullprep=common(reads)
                loss=sum(op.values())-pre-sum(fullprep.values())
                assert loss==q*(w==append(u,b))*(1+(h==u))
                base[h,a,b]=loss
                if w==append(u,b) and h!=u:
                    other=[g for g in I if g!=b]
                    assert all(fullprep[U[g]]==2-d/(k-2) for g in other)
                    rotate('drop',b,*other[:2],q,S,reads,fullprep)
                    rotate('zero-source-B',b,*other[:2],q+Q(1,2),S,reads,fullprep)
                elif h==u and a==b:
                    other=[g for g in I if g!=b]
                    rotate('zero-source-A',b,*other[:2],Q(1,2),S,reads,fullprep)
                elif h==u and a!=b:
                    other=[g for g in I if g not in (a,b)]
                    assert all(fullprep[U[g]]==2 for g in other)
                    rotate('pair',a,*other[:2],q,S,reads,fullprep)
                elif len(set(z))==k and z.count(b)==1 and max(map(z.count,I))==3:
                    j=next(g for g in I if z.count(g)==3)
                    other=[g for g in I if g not in (j,b)]
                    assert all(fullprep[U[g]]==2 for g in other)
                    rotate('full-hist',j,*other[:2],2*q,S,reads,fullprep)
    print('K',k,'base histories',len(base),'rotations',dict(rotations),'D, Dq',D,q)
    def prob(h):
        return factorial(k)//prod(factorial(h.count(g)) for g in I)
    def expectation(p,drop=(),pair=(),strong=False):
        first={}
        dif=set()
        total=Q(0)
        worst=0
        for h,a,b in base:
            w=append(h,a)
            v=base[h,a,b]
            if h!=u and b in drop and w==append(u,b):
                v+=q
            if h==u and pair and a!=b and a in pair and b in pair:
                v+=q
            if strong:
                z=append(w,b)
                v=2*q*(len(set(z))==k and max(map(z.count,I))==3)
            worst=max(v,worst)
            if v:
                total+=v*prob(h)*prod(p[g] for g in w)*p[b]
            if b==0:
                row=[]
            row.append(v)
            if b==k-1:
                f=first.setdefault(w,row)
                dif.add(tuple(x-y for x,y in zip(row,f)))
        rank=proj(list(dif))[1]
        assert worst==2*q
        return total/D,rank
    cases=0
    for weights in [list(range(1,k+1)),[1]*k,[0]+[1]*(k-1)]:
        p=[Q(x,sum(weights)) for x in weights]
        P=factorial(k)*prod(p)
        S=sum(x*x for x in p)
        for R in range(k+1):
            drop=sorted(I,key=p.__getitem__)[:k-R]
            cost,rank=expectation(p,drop)
            assert rank==R and cost==P*q/D*((2+alpha)*S+alpha*sum(p[j]**2 for j in drop))
            cases+=1
        assert expectation(p,strong=True)[0]==P*q/D*Q((k+1)*(k+2),3)*S
    p=[Q(1,k)]*k
    cpair,rpair=expectation(p,pair=(0,1))
    cpure,_=expectation(p,drop=(0,))
    assert rpair==k-1 and (cpair==cpure)==(k==5)
    rotation_cost=drop_cost=Q(0)
    for t in I:
        p=[Q(3 if g==t else 1,k+2) for g in I]
        rotation_cost+=expectation(p,pair=(0,1))[0]/k
        drop_cost+=expectation(p,drop=(0,))[0]/k
    assert rotation_cost<drop_cost
    print('K',k,'rank/cost checks',cases,'uniform pair/drop',cpair,cpure,
          'exchangeable mixture pair/drop',rotation_cost,drop_cost)
    algebra(k)
for k in (4,5):
    run(k)
print('OK')
