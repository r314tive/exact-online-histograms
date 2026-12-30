"""Independent symbolic audit of integer affine forms for exact online sampling.
Run from any directory via python3 -IBS /path/to/symbolic.py.
No imports from validators, generators, solvers, LP or rank certificates.
"""
from pathlib import Path
from math import comb, lcm, prod
from collections import Counter
from itertools import product, permutations, combinations, combinations_with_replacement
from functools import cache
from fractions import Fraction as Q
import hashlib, json, os, platform, re, sys

if not __debug__:
    raise SystemExit('Run with assertions enabled')
HERE=Path(__file__).resolve().parent
U=HERE.parent
TAB=U/'refute180'/'step186'
SOURCE=U.parent/'exact'/'data'/'machine179.json'
A=tuple(range(5)); I=A[1:]
Y=tuple(combinations_with_replacement(A,5)); V=tuple(combinations_with_replacement(A,4))
U4={i:tuple(c for c in A if i!=c) for i in A}
K=dict(zip(I,(44,33,26,20)))
HALF=(Q(1,2),Q(1,2),0,0)
STAR=(0,1,0,0)
BAR=(Q(1,4),)*4
E4=tuple(tuple(int(i==j) for j in I) for i in I)
ZERO=(0,)*7
def C(n):return (n,0,0,0,0,0,0)
def mul(n,x):return tuple(n*m for m in x)
def plus(x,y):return tuple(a+b for a,b in zip(x,y,strict=True))
def minus(x,y):return tuple(a-b for a,b in zip(x,y,strict=True))
def total(it):
    v=ZERO
    for x in it:v=plus(v,x)
    return v
def lo(x):return x[0]+min(0,*x[1:4])+min(0,*x[4:])
def hi(x):return x[0]+max(0,*x[1:4])+max(0,*x[4:])
def at(x,p,q):return x[0]+sum(k*z for k,z in zip(x[1:],(*p[:3],*q[:3]),strict=True))
def flat(x):return not any(x[1:])
def times(x,y):
    if flat(x):return mul(x[0],y)
    assert flat(y),("quadratic term",x,y)
    return mul(y[0],x)
def reduced(p,q):
    # Eliminate p4,q4 before calculations. Coordinates independent in each affine hull.
    return (p[3]+q[3],*(z-p[3] for z in p[:3]),*(z-q[3] for z in q[:3]))
P=tuple(reduced(z,(0,)*4) for z in E4)
Qv=tuple(reduced((0,)*4,z) for z in E4)
def w(*x):return tuple(sorted(x))
def key(x):return ''.join(map(str,x))
def uniq(items):
    assert len(items)==len(dict(items))
    return dict(items)
def get(f):
    b=f.read_bytes();h=hashlib.sha256(b).hexdigest()
    if f==SOURCE:assert h=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    print(h,f.name,flush=True)
    return json.loads(b,object_pairs_hook=uniq)
def measure(d,maxid):
    assert type(d)==dict
    out={}
    for k,item in d.items():
        assert re.fullmatch('0|[1-9][0-9]*',k) and int(k)<maxid
        assert type(item)==str and re.fullmatch('[1-9][0-9]*(/[1-9][0-9]*)?',item)
        val=Q(item)
        assert 0<val<=1
        out[int(k)]=val
    return out
def lift(doc,spec,N,fixed):
    assert set(doc)=={'k','layers'} and type(doc['k'])==int and doc['k']==5
    layers=doc['layers'];sizes=[126,179,N]
    assert type(layers)==list and all(type(x)==list for x in layers) and list(map(len,layers))==sizes
    d={};routes=set();vary=set();targets=set();qmove=set()
    # layer identifiers (0,1,2) and is_continuation flag. Branch -1 is the single skip.
    for t,layer in enumerate(layers):
        for i,row in enumerate(layer):
            assert set(row)==({'skip','read'}|({'next_skip','next_read'} if t<2 else set()))
            for nxt in range(1+(t<2)):
                s='next_' if nxt else ''
                count=sizes[t+1] if nxt else 126
                read=row[s+'read'];assert type(read)==list and len(read)==5
                for c,z in enumerate([row[s+'skip'],*read],-1):
                    for j,v in measure(z,count).items():d[t,nxt,i,c,j]=C(v)
    seen=set()
    for rec in spec:
        assert type(rec)==list and len(rec)==12
        h,i,c,j,*z=rec
        assert all(type(x)==int for x in (h,i,c,j)) and h in (0,1)
        assert 0<=i<sizes[h+1] and -1<=c<=4 and 0<=j<(126 if h else N)
        assert all(type(x) in (str,int) for x in z)
        z=list(map(Q,z)); assert sum(z[:4])==sum(z[4:])==0 and any(z)
        if fixed:assert not any(z[:4])
        name=h+1,1-h,i,c,j
        assert name not in seen;seen.add(name)
        d[name]=plus(d.get(name,ZERO),reduced(z[:4],z[4:]))
        if h:
            vary.add(i)
            if any(z[4:]):qmove.add(i)
        else:
            routes.add((i,c));targets.add(j)
    assert not vary&targets
    scale=lcm(2016,*(x.denominator for v in d.values() for x in v))
    entries={}
    for (t,n,i,c,j),v in d.items():
        assert lo(v)>=0 and hi(v)<=1
        val=mul(scale,v)
        assert all(x.denominator==1 for x in val)
        entries.setdefault((t,n,i,c),{})[j]=tuple(map(int,val))
    print('scale',scale,'axes',len(spec),'moving responses',len(vary),'incl q',len(qmove),'routes',sorted(routes),'dest',sorted(targets))
    out=[[],[],[]];branches={};reach=[set(range(126)),set(),set()]
    common=0
    for t,layer in enumerate(layers):
        for i in range(len(layer)):
            def entry(n,c):return entries.get((t,n,i,c),{})
            raw={}
            S=total(entry(0,-1).values())
            for j,m in entry(0,-1).items():raw[-1,Y[j]]=m
            for c in A:
                assert plus(total(entry(0,c).values()),S)==C(scale)
                for j,m in entry(0,c).items():
                    v=list(Y[j]);assert c in v
                    v.remove(c);raw[c,tuple(v)]=m
            # A common minimum c is certified via exact linear inequalities on the product.
            for v in V:
                L=[raw.get((c,v),ZERO) for c in A]
                candidates=[x for x in L if all(lo(minus(y,x))>=0 for y in L)]
                assert candidates,(t,i,v,'no global minimum')
                if t==2:common+=1
                if any(candidates[0]):raw[-2,v]=candidates[0]
            out[t].append(raw)
            if t==2:continue
            assert total(entry(1,-1).values())==S,(t,i,'decision differs on continuation')
            for c in (-1,*A):
                m=entry(1,c)
                branches[t,i,c]=m
                if c>=0:assert plus(total(m.values()),S)==C(scale)
                if i in reach[t]:reach[t+1].update(k for k,u in m.items() if lo(u)>0)
    print('common minima',common,'states on uniformly positive paths',list(map(len,reach)),flush=True)
    if list(map(len,reach))!=sizes:
        # A vertex may have a different witness path to a state.
        for p,q in product(E4,repeat=2):
            for t in (0,1):
                assert set.union(*(set(k for k,u in m.items() if at(u,p,q)>0)for(r,_,_),m in branches.items()if r==t))==set(range(sizes[t+1]))
    return out,branches,scale
@cache
def ways(z,y):
    return prod(comb(z.count(c),y.count(c)) for c in A)
@cache
def gold(z):
    # Direct hypergeometric product. Compute skip by minimization over the answered histograms.
    scale=comb(len(z)+1,5); answers={};prep=0
    for y in Y:
        law=[ways(w(*z,c),y) for c in A];low=min(law)
        if low:answers[-1,y]=low
        for c,n in enumerate(law):
            if n>low:
                v=list(y);v.remove(c)
                answers[c,tuple(v)]=n-low
    for v in V:prep+=min(answers.get((c,v),0)for c in A)
    phi=min(ways(z,x)for x in U4.values())
    assert prep==comb(len(z),4)-5*phi
    assert sum(r for (c,v),r in answers.items()if c==-1)==comb(len(z),5)+phi
    return answers,prep,scale
def deficits(z,d,D):
    law,opt,base=gold(z)
    observed={k:val for k,val in d.items() if k[0]!=-2}
    assert observed.keys()==law.keys(),(z,observed.keys()^law.keys())
    assert D%base==0
    assert all(v==C(m*(D//base))for k,m in law.items() for v in [observed[k]]),(z,'stop law')
    real=total(v for (c,_),v in d.items() if c==-2)
    result=minus(C(opt*(D//base)),real)
    assert lo(result)>=0
    return result
def pull(terminal,br,t,i,c):
    out={}
    for a in ((-1,c)if c>=0 else (-1,)):
        for j,r in br[t,i,a].items():
            for y,v in terminal[j].items():out[y]=plus(out.get(y,ZERO),times(r,v))
    return out
def form(h,a,b,fixed):
    # Desired gap in units of 1/2016. h is the histogram of the first five, a the sixth.
    z=w(*h,a)
    if len(set(z))==5:
        r=next(i for i in A if z.count(i)==2)
        if r==0:return C(136 if b==0 else 24)
        if b!=r:return ZERO
        return C(64 if h==A or a==0 else 32)
    if len(set(z))!=4 or z.count(0)<2:return ZERO
    i=next(i for i in I if i not in z)
    pi=C(fixed[i-1])if fixed else P[i-1]
    u=plus(C(16),mul(2,Qv[i-1])) if not b else C(7 if b==i else 8)
    return mul(z.count(0),plus(mul(8,pi),u))
def audit(doc,spec,N,fixed,only_q=None):
    out,br,D=lift(doc,spec,N,fixed)
    for i,h in enumerate(Y):assert deficits(h,out[0][i],D)==ZERO
    for i,h in enumerate(Y):
        for a in A:
            assert deficits(w(*h,a),pull(out[1],br,0,i,a),D*D)==ZERO
    answer={}
    for b in A:
        # Work backwards. The full response is linear in p1..p3,q1..q3 or the test stops.
        stage=[pull(out[2],br,1,i,b)for i in range(179)]
        for i,h in enumerate(Y):
            for a in A:
                z=w(*h,a,b)
                num=deficits(z,pull(stage,br,0,i,a),D**3)
                gap=tuple(Q(x,D**3//2016)for x in num)
                if N!=176:
                    target=form(h,a,b,fixed)
                    if only_q is not None:target=C(at(target,fixed,only_q))
                    assert gap==target,(h,a,b,gap,target)
                answer[h,a,b]=gap
    assert len(answer)==3150
    # Count by enumerating every ordered prefix, no multinomial formula.
    avg=total(mul(counts[h,a]*5,v) for (h,a,b),v in answer.items())
    print('stops 6,7,8 PASS, 126+630+3150 ordered representatives, previous losses zero')
    print('sum/2016',avg,'mean',Q(avg[0],2016*5**8),'peak',Q(max(map(hi,answer.values())),2016))
    if N!=176:
        assert avg==C(48*2016*25)
        assert max(map(hi,answer.values()))==max(map(lo,answer.values()))==136
    return answer,out,br,D

def transport(br,D):
    # Generate the group using adjacent transpositions on the full law of the six-letter state.
    mu={}
    for i,h in enumerate(Y):
        for a in A:
            value=Counter()
            for c in (-1,a):
                for j,v in br[0,i,c].items():
                    assert flat(v)
                    value[j]+=v[0]
            assert sum(value.values())==D
            mu[h,a]=value
    sig={tuple(r[s] for r in mu.values()):s for s in range(179)}
    assert len(sig)==179
    skip={j:set(Y) for j in range(179)}
    for (h,a),law in mu.items():
        ys={v for c,v in gold(w(*h,a))[0]if c==-1}
        for j in law:skip[j]&=ys
    possible={(j,c) for j in skip for c in (-1,*A)if c>=0 or skip[j]}
    assert possible=={(s,a)for(t,s,a),m in br.items()if t==1 and m}
    assert len(possible)==1049
    for i in I:
        v=w(0,*U4[i]);past=mu[A,0]
        assert skip[K[i]]=={v} and {j for j in past if v in skip[j]}=={K[i]}
        assert Q(past[K[i]],D)==Q(41,336)
    print('PASS 25 impossible seventh skips, unique suppliers at 012340')
    generators={}
    for i in range(1,4):
        pi=list(A);pi[i:i+2]=pi[i:i+2][::-1];pi=tuple(pi)
        rows=[mu[w(*(pi[x]for x in h)),pi[a]]for h,a in mu]
        action=tuple(sig[tuple(r[s] for r in rows)]for s in range(179))
        assert tuple(action[action[k]]for k in range(179))==tuple(range(179))
        generators[pi]=action
    group={A:tuple(range(179))}
    for _ in range(7):
        for pi,M in list(group.items()):
            for tau,T in generators.items():
                pt=tuple(tau[j]for j in pi);mt=tuple(T[j]for j in M)
                assert group.setdefault(pt,mt)==mt
    assert len(group)==24
    for pi,M in group.items():
        for (h,a),law in mu.items():
            nh=w(*(pi[x]for x in h))
            assert mu[nh,pi[a]]==Counter({M[j]:v for j,v in law.items()})
            for b in A:
                # Affine costs transport, including the direction of the q action.
                f=form(h,a,b,None);g=form(nh,pi[a],pi[b],None)
                if f==g and flat(f):continue
                for p,q in product(E4,repeat=2):
                    assert at(f,[p[pi[k]-1]for k in I],[q[pi[k]-1]for k in I])==at(g,p,q)
    assert {pi[2]for pi in group}==set(I)
    assert {tuple(sorted(pi[1:3])) for pi in group}==set(combinations(I,2))
    print('PASS 24 permutations of 630 laws and 3150 affine costs, all 10 exceptional p',flush=True)
    return mu
def compare(base,answer):
    for q in [BAR,*E4]:
        diff={k:at(v,BAR,q)-base[k][0]for k,v in answer.items()}
        assert max(diff.values())==0
        improved=sum(5*counts[h,a] for (h,a,b),v in diff.items()if v<0)
        assert improved==(33600 if q==BAR else 30300)
    print('PASS uniform p vs machine179, improved 33600 for central q, 30300 for each vertex q')
def rank(rows):
    piv={}
    for row in rows:
        a=tuple(map(Q,row))
        for j in sorted(piv):
            if a[j]:a=minus(a,mul(a[j],piv[j]))
        if any(a):
            k=next(i for i,x in enumerate(a)if x)
            piv[k]=mul(1/a[k],a)
    return len(piv)

def rankmod(rows):
    # A nonzero minor over F_1009 is nonzero over Q. No upper bound taken from modular rank.
    P=1009
    piv={}
    for d in rows:
        a={j:v%P for j,v in d.items()if v%P}
        while a:
            j=min(a)
            if j not in piv:
                inv=pow(a[j],-1,P)
                piv[j]={k:v*inv%P for k,v in a.items()}
                break
            c=a[j]
            for k,v in piv[j].items():
                a[k]=(a.get(k,0)-c*v)%P
                if not a[k]:del a[k]
    return len(piv)
def branches(T,out):
    data={}
    for (t,s,a),m in T.items():
        if t!=1:continue
        row={}
        for j,r in m.items():
            for y,v in out[2][j].items():
                row[y]=plus(row.get(y,ZERO),times(r,v))
        data[s,a]=row
    return data
def staticproof(nm,whole,big,S,PL,D,words,local):
    moving=(45,-1)
    dynamic={r for r in big if any(not flat(v)for v in whole[r].values())}
    print('varying pure rows',sorted(dynamic))
    assert dynamic=={moving}
    # Integer S,P columns at the origin p=q=e4. All rows except one constant.
    def raw(rr):return {k:v[0]for k,v in whole[rr].items()if k[0]<0}
    const=[raw(r)for r in sorted(big-{moving})]
    assert rankmod(const)==152
    if nm=='one186':assert len(PL)==152
    r=whole[moving]
    print('changing pure coordinates',[(c,key(h),tuple(str(Q(x,S*S))for x in v))for(c,h),v in r.items()if c<0 and not flat(v)])
    assert any(v[1] for (c,h),v in r.items()if c<0)
    expected={(0,0,2,3):(0,2,1,3,0,0,0),(0,0,2,4):(8,-1,0,-4,0,0,0),(0,0,3,4):(4,-1,-1,1,0,0,0)}
    assert {(c,h):mul(69,v) for (c,h),v in r.items()if c<0 and not flat(v)}=={(-2,h):mul(S*S,v)for h,v in expected.items()}
    for v in expected.values():assert sum(t*k for t,k in zip((-4,5,1),v[1:4]))==0
    # Graph kernel dimensions and shared edges from the physical constant rows themselves.
    def drow(z):
        return {k:x for k,v in enumerate(words)if (x:=3*z.get((-2,v),0)-sum((1+v.count(c))*z.get((-1,w(*v,c)),0) for c in A))}
    dd=[drow(z)for z in const]
    print('constant pure rank mod 1009 (S,P), Delta, Delta projected to edges',rankmod(const),rankmod(dd),rankmod([{k:v for k,v in z.items()if k in local[0]}for z in dd]))
    assert rankmod([{k:v for k,v in z.items()if k in local[0]}for z in dd])==6
    # In fact projection to each local block has rank at most 4 on the whole row space at fixed p.
    projected=[(rankmod([{k:v for k,v in z.items()if k in local[i]}for z in dd]),rank(tuple(D[j][k]for k in local[i])for j in PL))for i in I]
    assert projected==[(4,4)]*4
    print('rank on each local block',projected)
    # Test that any labelwise preparation equals branchwise common mass on each branch.
    # This is NOT required to prove the upper bound.
    fail=[]
    for r,z in whole.items():
        for v in V:
            p=z.get((-2,v),ZERO)
            rem=[minus(z.get((c,v),ZERO),p)for c in A]
            assert min(map(lo,rem))>=0
            if ZERO not in rem:fail.append((r,v))
    print('branch/part pairs lacking a common zero free coordinate',len(fail))
    assert not fail

def freeze_test(out,T,S,mu):
    # Derive a concrete failure when only the 45-skip coefficients are fixed to their central values.
    v=next((h,a)for(h,a),z in mu.items()if z[45])
    i=Y.index(v[0]);a=v[1];b=0
    test=dict(T)
    test[1,45,-1]={k:C(at(x,BAR,BAR))for k,x in T[1,45,-1].items()}
    def row(tab):
        stage=[pull(out[2],tab,1,j,b) for j in range(179)]
        return pull(stage,tab,0,i,a)
    bad=row(test);ok=row(T)
    assert bad.keys()==ok.keys()
    for c,u in sorted(ok):
        if c<0:continue
        d=minus(bad[c,u],ok[c,u])
        e=at(d,E4[0],E4[3])
        if e:
            print('NEG freeze',key((*v[0],a,b,c)),'read answer',key(w(*u,c)),'target',Q(at(ok[c,u],E4[0],E4[3]),S**3),'wrong',Q(at(bad[c,u],E4[0],E4[3]),S**3),'excess',Q(e,S**3))
            return
    assert False,'freeze did not change read answer'

def decompose_basis(generators):
    """Ordinary row elimination with provenance. Every use below checks all signs again."""
    basis={}
    def add(a,b,m):
        for j,t in b.items():
            z=a.get(j,0)+m*t
            if z:a[j]=z
            else:a.pop(j,None)
    def reduce_row(row,comb):
        r=dict(row)
        while r:
            k=min(r,key=lambda t:(t[0]!=-1,t))
            if k not in basis:return k,r,comb
            y,z=basis[k]
            mult=-r[k]
            add(r,y,mult);add(comb,z,mult)
        return None,r,comb
    for j,g in enumerate(generators):
        k,v,z=reduce_row(g,{j:1})
        assert v,('dependent',j)
        basis[k]=({u:Q(t,v[k])for u,t in v.items()},{u:Q(t,v[k])for u,t in z.items()})
    def represent(row):
        k,v,z=reduce_row(row,{})
        assert not v,('outside span',v)
        assert all(t<0 for t in z.values()),('negative coefficient',z)
        return {k:-v for k,v in z.items()}
    return represent

def vertices(out,T,S,pack):
    """Independent 185 recoding of the entire one186 branch family over each fixed vertex p."""
    def evaluate(z,p,q,den):return {k:v for k,m in z.items()if (v:=Q(at(m,p,q),den))}
    def free(z):
        return {(c,v):t for (c,v),x in z.items()if c>=0 and(t:=x-z.get((-2,v),0))}
    def mass(z):
        y=[sum(t for (a,v),t in z.items()if a in (-1,c)) for c in A]
        assert len(set(y))==1 and y[0]>0
        return y[0]
    def normal(z):
        m=mass(z)
        assert min(z.values())>0
        for v in V:assert min(z.get((c,v),0)for c in A)==z.get((-2,v),0)
        return {k:x/m for k,x in z.items()}
    def M(i):return K[i],-1
    def G(i):return K[i]+1,i
    for h in I:
        p=E4[h-1];q=E4[-1]
        full={r:evaluate(z,p,q,S*S)for r,z in pack.items()}
        # Keep the first 166 labels and twelve full rows. For the other 16 exceptional
        # branches obtain transition weights by solving an overdetermined system.
        mainrows=[(K[i],0)for i in I]+[(K[i]+1,0)for i in I]
        mainrows+=[M(i)if ((i==h)!=(h==1))else G(i) for i in I]
        extra=[normal(free(full[K[i]+1,1+i%4]))for i in I]
        for j in I:
            if j==h:continue
            u=w(0,0,*(t for t in I if t not in (h,j)))
            extra.append(normal(free(full[M(j)]))if h!=1 else {(c,U4[1]if c==j else u):Q(1)for c in A})
        fixed=[normal(evaluate(z,p,q,S))for z in out[2][:166]]+extra
        assert len(fixed)==173 and all(mass(z)==1 for z in fixed)
        # 158 original independent generators, plus seven new ones. Test exact cone membership.
        slots=[*range(158),*range(166,173)]
        solve=decompose_basis([fixed[i]for i in slots])
        tr={};new=0
        for r,z in full.items():
            old=evaluate(T[1,*r],p,q,S)
            if set(old)<=set(range(166)):tr[r]=old
            elif r in mainrows:tr[r]={173+mainrows.index(r):mass(z)}
            else:
                tr[r]={slots[i]:v for i,v in solve(z).items()};new+=1
        assert new==16 and set.union(*(set(rr)for rr in tr.values()))==set(range(185))
        for q in E4:
            wanted={r:evaluate(z,p,q,S*S) for r,z in pack.items()}
            labels=fixed+[normal(wanted[r])for r in mainrows]
            for r,t in tr.items():
                assert all(x>0 for x in t.values())
                ans=Counter()
                for j,u in t.items():
                    for k,v in labels[j].items():ans[k]+=u*v
                assert dict(ans)==wanted[r]
        print('PASS 185 recoding at p=e'+str(h),'1074 same full branch rows at all q, 16 cone solves on 165 independent generators')

def bridge(nm,fixed,mu,out,T,S,br):
    # Realized rows. No dual or LP reconstruction here.
    jset=set(range(len(out[2])))
    routes={(s,a):m for (t,s,a),m in T.items() if t==1 and m}
    possible={(s,a)for(t,s,a),m in br.items()if t==1 and m}
    print('nonzero/eligible branches',len(routes),len(possible),'missing',sorted(possible-set(routes)))
    assert set(routes)<=possible and len(possible)==1049
    for i in I:
        mass=total(routes[K[i],-1].values())
        assert mul(41*56,mass)==C(896*S)
        assert set(v for (c,v) in out[1][K[i]] if c==-1)=={w(0,*U4[i])}
    def active(rr):return {j for r in rr for j,m in routes.get(r,{}).items()if any(m)}
    def mix(r,tag,v):
        return total(times(t,out[2][j].get((tag,v),ZERO))for j,t in routes[r].items())
    def free(r,c,v):return minus(mix(r,c,v),mix(r,-2,v))
    def edge(i,j):return w(0,0,*(t for t in I if t not in (i,j)))
    x={};rho={}
    for i in I:
        M=(K[i],-1);R=(K[i]+1,1+i%4);Qb=(K[i]+1,i)
        rho[i]=mul(Q(69*56,112*S*S),free(R,0,U4[i]))
        for j in I:
            if i==j:continue
            u=edge(i,j); x[i,j]=mul(Q(123*56,224*S*S),free(M,i,u))
            for r in (R,Qb):
                assert mul(Q(69*56,112*S*S),free(r,j,u))==x[i,j]
            assert lo(x[i,j])>=0 and hi(x[i,j])<=1
        assert total(x[i,j]for j in I if i!=j)==plus(C(1),mul(2,C(fixed[i-1])if fixed else P[i-1]))
    assert all(x[i,j]==x[j,i]for i,j in x) and total(rho.values())==C(1)
    print('PASS individual seventh skips, symmetric exceptional edges, degree 1+2p as forms')
    print('edge weights at center',[(str(i)+str(j),str(at(v,BAR,BAR)))for (i,j),v in x.items()if i<j],'rho',list(str(at(v,BAR,BAR))for v in rho.values()))
    def pure(j):
        z=out[2][j]
        return (-1,A)not in z and total(v for(c,u),v in z.items() if c<0)==C(S)
    purelist=set(filter(pure,jset))
    strict=[min(lo(minus(C(S),total(v for(c,u),v in z.items()if c==-2 or (c==-1 and u!=A))))for j,z in enumerate(out[2])if j not in purelist)]
    print('pure',len(purelist),'nonpure',len(jset-purelist),'nonpure lower bound at any corner',Q(strict[0],S))
    assert strict[0]>0
    # Reconstruct the 790 basic branches from z not full and zero deficit in all profiles.
    # Such inputs have no final skip u and no flexible mass.
    gr={}
    for (h,a),dist in mu.items():
        for b in A:
            z=w(*h,a,b); sig=(b,z,tuple(sorted(dist.items())))
            gr[sig]=form(h,a,b,None)
    pa={(b,z,m):{(s,c)for s,v in m for c in (-1,b)if(s,c)in possible}
        for (b,z,m),f in gr.items()if len(set(z))<5 and f==ZERO}
    ban=[(w(i,*U4[j]),w(i,i,k,k,l))for i,j,k,l in permutations(I)]
    good={z for b,z,m in pa if not any(ways(z,y)and ways(z,r) for y,r in ban)}
    aa=set.union(*(v for (b,z,m),v in pa.items()if z in good))
    print('group sizes',len(gr),len(pa),len(good),len(aa))
    assert (len(gr),len(pa),len(good),len(aa))==(1070,911,275,790)
    # Further preparations at U_j only, in the realized support.
    Ponly={r for r,l in routes.items()if all(all(c!=-1 and v in U4.values() for (c,v)in out[2][j]) for j in l)}
    MT=dict(zip(I,((0,65,62,60),(88,0,71,69),(92,79,0,73),(94,81,76,0))))
    NT=dict(zip(I,((133,170),(135,174),(137,176),(139,177))))
    Z={(i,p):NT[i] if p==0 else (MT[i][p-1],MT[i][p-1]+1)for i in I for p in U4[i]}
    fmc={(K[j]+u,i)for i,j in permutations(I,2)for u in (0,2,3,4,5)}
    fmc|={(s,-1)for s0 in Z.values()for s in s0}
    more={(K[i]+1,-1)for i in I}|{(K[i]+2,0)for i in I}
    sub=aa|fmc|Ponly;big=sub|more
    print('observed U-only',len(Ponly),'new among these',sorted(Ponly-aa-fmc),'selected',len(sub),len(big))
    assert (len(Ponly-aa-fmc),len(sub),len(big))==(20,846,854)
    PL=active(big)
    assert PL<=purelist
    L={(132+2*i,j)for i,j in permutations(I,2)}
    A59=L|{(75,s)for s in (-1,*A)}|{(22,4)}|{(K[i],i)for i in I}|{(132+2*i,-1)for i in I}
    A59|={(s,p) for (i,p),ss in Z.items()for s in ss}
    assert len(A59)==59
    own=active(A59)-PL
    print('m',len(PL),'n',len(own),'charged separately',len(jset-PL-own))
    def center(v):return at(v,BAR,BAR)
    def delta(j,v):
        resp=out[2][j]
        return center(minus(mul(3,resp.get((-2,v),ZERO)),total(mul(v.count(c)+1,resp.get((-1,w(*v,c)),ZERO))for c in A)))
    words=[v for v in V if len(set(v))==3]
    assert len(words)==30
    D={j:tuple(delta(j,v)for v in words) for j in jset}
    local={i:tuple(k for k,v in enumerate(words)if v.count(i)==2)for i in A}
    def project(x,i):return tuple(x[k] for k in local[i])
    def dr(r):return tuple(sum(center(m)*D[j][k]for j,m in routes.get(r,{}).items())for k in range(30))
    dims=[];fm=[]
    for i in I:
        F=[tuple(-sum(v)for v in zip(*(dr((K[j]+u,i))for u in (3,4,5))))for j in I if j!=i]
        Ms=[plus(mul(56,dr((r,-1))),mul(41,dr((s,-1)))) for (k,p),(r,s)in Z.items()if k==i]
        EZ={(75,i)}|{(s,p)for (k,p),ss in Z.items()if k==i for s in ss}
        j0=PL&active(EZ)
        for l in I:
            if l!=i:
                for j in I:
                    if j not in (i,l):
                        j0|={t for t in PL&active({(132+2*i,l)})if(-1,w(i,*U4[j])) in out[2][t]}
        H=F+Ms+[D[j]for j in j0]
        assert all(not any(project(v,k)) for v in H for k in A if k!=i)
        dims.append(rank(project(v,i)for v in H))
        fm.append(rank(project(v,i)for v in F+Ms))
    zlabels={j for j in own&active({(75,0)}|{(K[i],i)for i in I})if any(project(D[j],0))}
    edges=[project(D[j],0)for j in PL]
    axes=[k for k in range(6)if any(v[k] and sum(map(bool,v))==1 for v in edges)]
    print('at center d',dims,'z',len(zlabels),'raw P edge rank',rank(edges),'axis count',len(axes))
    print('fixed F+M ranks',fm)
    assert 6 not in dims or len(jset)>185+int(fixed is None)
    if nm in ('one186','static187'):
        pack=branches(T,out)
        staticproof(nm,pack,big,S,PL,D,words,local)
        assert fm==[4]*4
        assert all(x[i,j]==plus(P[i-1],P[j-1])for i,j in x)
        if nm=='one186':
            assert all(flat(v) for j in PL for v in out[2][j].values())
            moving={(s,a,j)for(t,s,a),weights in T.items()for j,v in weights.items() if not flat(v)}
            assert moving=={(45,-1,j)for j in (129,130,131)}
            for j,u in zip((129,130,131),[(0,0,2,3),(0,0,2,4),(0,0,3,4)]):
                assert out[2][j][-2,u]==C(S)
                assert mul(S,T[1,45,-1][j])==pack[45,-1][-2,u]
            freeze_test(out,T,S,mu)
            vertices(out,T,S,pack)
        return S,pack

def run():
    print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    print('validator SHA256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    global counts
    counts=Counter((w(*h[:5]),h[5])for h in product(A,repeat=6))
    assert len(counts)==630 and sum(counts.values())==15625
    print('prefix widths',end=' ')
    sizes=[]
    for n in range(6):
        states={w(*h) for h in product(A,repeat=n)};sizes.append(len(states))
        if n<5:
            for z in states:
                answers={w(*z,c)for c in A}
                assert len(answers)==5
    assert sizes==[1,5,15,35,70,126]
    print(sizes)
    original=get(SOURCE)
    base,old,br,D=audit(original,[],176,None)
    mu=transport(br,D)
    names={'staticStar185':STAR,'staticPath185':HALF,'one186':None,'static187':None,'static186':None}
    packs={}
    for nm in (sys.argv[1:] or names):
        fp=TAB/(nm+'.json')
        if not fp.exists() and nm=='static186':
            print('static186.json absent at audit time');continue
        doc=get(fp);spec=get(TAB/(nm+'-axes.json'))
        assert doc['layers'][0]==original['layers'][0]
        changed=[k for k,(a,b) in enumerate(zip(doc['layers'][1],original['layers'][1],strict=True)) if (a['skip'],a['read'])!=(b['skip'],b['read'])]
        print('changed 7th-state responses',len(changed))
        if nm.startswith('static'):assert not any(n==0 for n,*_ in spec)
        answer,out,T,S=audit(doc,spec,int(nm[-3:]),names[nm])
        if not names[nm]:compare(base,answer)
        inconsistent=[k for k,(a,b)in enumerate(zip(out[1],old[1])) if total(v for (c,y),v in a.items()if c==-1)[0]*D!=total(v for (c,y),v in b.items()if c==-1)[0]*S]
        print('7th original stop incompatible with new transitions on',len(inconsistent),'states',inconsistent)
        if nm in ('one186','static187','staticStar185','staticPath185'):
            s=88 if nm in ('one186','static187')else 76
            h,a=next((h,a)for(h,a),v in mu.items()if v[s])
            assert len(changed)==48 and len(inconsistent)==34
            assert Q(mu[h,a][s],D)==Q(1,6)
            assert not T[1,s,-1]and Q(total(br[1,s,-1].values())[0],D)==Q(2,7)
            print('NEG old decoder',s,key((*h,a)),'reached 1/6, old skip 2/7 new skip 0')
        packs[nm]=bridge(nm,names[nm],mu,out,T,S,br)
    if 'one186' in packs and 'static187' in packs:
        assert packs['one186']==packs['static187']
        print('PASS same complete B rows in one186/static187')
    print('PASS symbolic audit')
if __name__=='__main__':run()
