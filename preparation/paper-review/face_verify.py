"""Affine dimension and constructive local coordinates for free continuations. Python 3.9+, no LP software, no project imports."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run without -O")
ROOT = Path(__file__).resolve().parents[1]
A = range(5)
# Derive answer indices and prefix frequencies directly from all ordered x.
X = Counter(tuple(sorted(x)) for x in product(A, repeat=5))
Y = sorted(X)
index = {x:i for i,x in enumerate(Y)}
assert len(Y)==126 and sum(X.values())==3125

def no_repeats(pairs):
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)

def load(name):
    raw = (ROOT/name).read_bytes()
    print(name,sha256(raw).hexdigest())
    return json.loads(raw,object_pairs_hook=no_repeats)

def old(c,y):
    v = list(Y[y])
    v.remove(c)
    return tuple(v)

def common(row):
    # Return the maximum amount preparable by this individual read decoder.
    masses = defaultdict(lambda: [0]*5)
    for (c,y),p in row.items():
        if c>=0:
            masses[old(c,y)][c] = p
    return sum(min(v) for v in masses.values())

@lru_cache(None)
def demand(z):
    # n=6,7,8. Enumerate position subsets including the new position.
    # Take the common skip part of the full answers, then remove it.
    counts = []
    for c in A:
        past = z+(c,)
        counts.append(Counter(index[tuple(sorted(t))] for t in combinations(past,5)))
    skip = counts[0].copy()
    for r in counts[1:]:
        skip &= r
    row = {(-1,y):v for y,v in skip.items()}
    for c,r in enumerate(counts):
        assert sum(r.values())==comb(len(z)+1,5)
        for y,p in (r-skip).items():
            row[c,y]=p
    return row,common(row)

def parse(row,n):
    def group(items,lim):
        result = {int(k):F(v) for k,v in items.items()}
        assert len(result)==len(items)
        assert all(0<=j<lim and x>0 for j,x in result.items())
        return result
    assert set(row)==({'skip','read'} | ({'next_skip','next_read'} if n else set()))
    assert len(row['read'])==5
    resp = {(-1,y):m for y,m in group(row['skip'],126).items()}
    skip = sum(resp.values())
    for c in A:
        rr = group(row['read'][c],126)
        assert sum(rr.values())+skip==1
        resp.update({(c,y):m for y,m in rr.items()})
    go = {}
    if n:
        assert len(row['next_read'])==5
        go[-1]=group(row['next_skip'],n)
        assert sum(go[-1].values())==skip
        for c in A:
            go[c]=group(row['next_read'][c],n)
            assert sum(go[c].values())+skip==1
    return resp,common(resp),go,skip

def mix(layer,mu):
    stop = Counter()
    prep = 0
    assert sum(mu.values())==1
    for i,m in mu.items():
        response,p,_,_ = layer[i]
        prep += m*p
        for key,v in response.items():
            stop[key]+=m*v
    return stop,prep

def step(layer,mu,b):
    out = Counter()
    for i,m in mu.items():
        for branch in (-1,b):
            for j,p in layer[i][2][branch].items():
                out[j]+=m*p
    assert sum(out.values())==1
    return out

def checked(layer,mu,z):
    d = comb(len(z)+1,5)
    row,best = demand(z)
    stop,prep = mix(layer,mu)
    assert stop=={t:F(v,d) for t,v in row.items()}
    assert prep<=F(best,d)
    return F(best,d)-prep

def replay(doc):
    assert doc['k']==5 and [len(x) for x in doc['layers']]==[126,179,1037]
    first,mid,final = [[parse(r,n) for r in l] for l,n in zip(doc['layers'],(179,1037,0))]
    groups = {}
    reached,last = set(),set()
    losses = Counter()
    for i,x in enumerate(Y):
        assert not checked(first,{i:1},x)
        for a in A:
            w = x+(a,)
            mu = step(first,{i:1},a)
            reached.update(mu)
            assert not checked(mid,mu,tuple(sorted(w)))
            for b in A:
                z=tuple(sorted(w+(b,)))
                nu=step(mid,mu,b)
                last.update(nu)
                loss=checked(final,nu,z)
                key=b,z,tuple(sorted(mu.items()))
                assert loss>=0
                rec=groups.setdefault(key,[0,loss])
                assert rec[1]==loss
                rec[0]+=X[x]
                losses[loss]+=5*X[x]
    assert len(reached)==179 and len(last)==1037 and sum(losses.values())==5**8
    print("groups",len(groups),"peak",max(losses),"mean",sum(v*n for v,n in losses.items())/5**8)
    return mid,final,groups,losses

def tagorder(tag):
    c,y=tag
    if c<0:
        return (0,y)
    return (1,old(c,y),c)


from itertools import permutations

def transform(x,p):
    return tuple(sorted(p[c] for c in x))

def derive_face(orig,mid,final,groups):
    first=[parse(r,179) for r in orig['layers'][0]]
    # Match the columns of the 630 x 179 forward kernel for each relabelling.
    by_word={(x,a):step(first,{i:1},a) for i,x in enumerate(Y) for a in A}
    signatures = [dict() for i in range(179)]
    for w,dist in by_word.items():
        for i,m in dist.items():signatures[i][w]=m
    keys={frozenset(s.items()):i for i,s in enumerate(signatures)}
    assert len(keys)==179
    perms=[]
    for p0 in permutations((1,2,3,4)):
        p=(0,)+p0
        pi=[keys[frozenset(((transform(x,p),p[a]),m) for (x,a),m in s.items())] for s in signatures]
        assert len(set(pi))==179
        perms.append((p,pi))
    def relabel(k,p,pi):
        if k==('T',): return k
        if len(k)==1: return (pi[k[0]],)
        i,b,c,v=k
        return pi[i],(p[b] if b>=0 else b),(p[c] if c>=0 else c),transform(v,p)
    # Represent all variables with their actual words; no imported LP indices.
    old_prefix={}
    allowed={}
    for b,z,mu in groups:
        w=list(z)
        w.remove(b)
        w=tuple(w)
        old_prefix[w,mu]=None
        supp={(c,Y[y]) for c,y in demand(z)[0]}
        for i,m in mu:
            assert m>0
            for a in (-1,b):
                if (i,a) not in allowed:allowed[i,a]=supp.copy()
                else:allowed[i,a]&=supp
    assert len(allowed)==179*6
    cols={(i,):None for i in range(179)}
    by_branch=defaultdict(list)
    for i,b in sorted(allowed):
        supp=allowed[i,b]
        vset=sorted({old(c,index[y]) for c,y in supp if c>=0})
        for c,y in sorted(supp):
            k=i,b,c,y
            by_branch[i,b].append(k)
            cols[k]=((c,y),)
        for v in vset:
            terms=tuple((c,tuple(sorted(v+(c,)))) for c in A)
            if set(terms)<=supp:
                k=i,b,-2,v
                by_branch[i,b].append(k)
                cols[k]=terms
    T=('T',)
    cols[T]=None
    assert len(cols)==39177
    # Compute each class by applying all 24 permutations. This only decodes
    # certificate row IDs; below, all bounds are proved in the full space.
    orbit={}
    next_class=0
    for k in cols:
        if k in orbit:continue
        mates=set(relabel(k,p,pi) for p,pi in perms)
        assert mates<=cols.keys() and mates.isdisjoint(orbit)
        for h in mates:orbit[h]=next_class
        next_class+=1
    assert len(set(orbit.values()))==2506
    # Establish a feasible full primal x directly using
    # the emitted stochastic machine, without accessing the primal LP solver.
    x={(i,):56*row[3] for i,row in enumerate(mid)}
    x[T]=F(68,3)
    for i,b in by_branch:
        nxt=mid[i][2][b]
        assert len(nxt)<=1
        if not nxt:continue
        j,p=next(iter(nxt.items()))
        resp=final[j][0]
        common_mass=defaultdict(lambda:[0]*5)
        for (c,y),val in resp.items():
            if c>=0: common_mass[old(c,y)][c]=val
        rest=Counter({(c,Y[y]):56*p*m for (c,y),m in resp.items()})
        for v,vector in common_mass.items():
            amount=56*p*min(vector)
            if amount:
                k=i,b,-2,v
                x[k]=amount
                for tag in cols[k]:rest[tag]-=amount
        for (c,v),val in rest.items():
            if val:x[i,b,c,v]=val
    assert set(x)<=cols.keys() and min(x.values())>=0

    raw=load('constrained/mean-face.json')
    dual={int(j):F(v) for j,v in raw.items()}
    assert len(dual)==len(raw)==1360 and all(j>=0 and v for j,v in dual.items())
    primal_cost=Counter()
    cert=[]
    bound=F(0)
    rows=set()
    row_count=0
    ids={}
    kinds=Counter()
    eqs=[]
    profiles={}
    def add(kind,meta,lhs,rhs):
        nonlocal row_count,bound
        row_count+=1
        # Encode equalities, P>=0/P<=best, and -P-T<=-best distinctly.
        lower=0 if kind=='common' else None if kind=='peak' else rhs
        value=sum(v*x.get(k,0) for k,v in lhs.items())
        assert (lower is None or value>=lower) and value<=rhs
        canonical=(lower,rhs,frozenset(lhs.items()))
        if canonical not in rows and lower==rhs:eqs.append(dict(lhs))
        rows.add(canonical)
        aggregated=Counter()
        for k,v in lhs.items():aggregated[orbit[k]]+=v
        reduced=(lower,rhs,frozenset((j,v) for j,v in aggregated.items() if v))
        if reduced in ids:return
        j=ids[reduced]=len(ids)

        mul=dual.get(j,0)
        if not mul:return
        edge=rhs if mul<0 else lower
        assert edge is not None and value==edge
        bound+=mul*edge
        cert.append((mul,canonical))
        kinds[kind]+=1
    for w,mu in old_prefix:
        skip=sum(m for (c,y),m in demand(w)[0].items() if c<0)
        add('skip',(w,mu),{(i,):6*m for i,m in mu},16*skip)
    for (i,b),keys0 in by_branch.items():
        for c in A:
            lhs={k:1 for k in keys0 if k[2]<0 or k[2]==c}
            lhs[i,]=-1 if b<0 else 1
            add('norm',(i,b,c),lhs,0 if b<0 else 56)
    offset=0
    for (b,z,mu),(n,loss) in groups.items():
        need,best=demand(z)
        joint=defaultdict(dict)
        prep={}
        for i,m in mu:
            for a in (-1,b):
                for k in by_branch[i,a]:
                    for tag in cols[k]:joint[tag][k]=6*m
                    if k[2]==-2:prep[k]=6*m
        assert set(joint)=={(c,Y[y]) for c,y in need}
        for c,y in sorted(need,key=tagorder):
            add('law',(z,b,c,Y[y],mu),joint[c,Y[y]],6*need[c,y])
        add('common',(z,b),prep,6*best)
        neg={k:-v for k,v in prep.items()}
        neg[T]=-1
        add('peak',(z,b,mu),neg,-6*best)
        for k,v in prep.items():primal_cost[k]-=n*v
        offset+=n*6*best
        profiles[b,z,mu]={k:-v for k,v in prep.items()}
        assert sum(x.get(k,0)*v for k,v in profiles[b,z,mu].items())+6*best==336*loss
    print('full rows',row_count,'distinct rows',len(rows),'orbits of variables',len(set(orbit.values())),
          'compressed rows',len(ids),'offset',offset)
    assert row_count==59939 and len(ids)==3508 and offset==15524250

    # Lift the dual to all columns. Every translated premise is a raw row.
    assert len(cert)==len(dual)
    residual=Counter({k:24*v for k,v in primal_cost.items()})
    for p,pi in perms:
        for mul,(lo,hi,lhs) in cert:
            translated=frozenset((relabel(k,p,pi),v) for k,v in lhs)
            assert (lo,hi,translated) in rows
            for k,v in translated:residual[k]-=mul*v
    assert min(residual.values())>=0
    assert bound==sum(v*x.get(k,0) for k,v in primal_cost.items())==-15443610
    assert (bound+offset)/(336*5**7)==F(48,15625)
    zeros={k for k in cols if residual[k]>0}
    assert len(zeros)==28318 and len({orbit[k] for k in zeros})==1688
    assert not any(x.get(k,0) for k in zeros)
    allowed=set(cols)-zeros
    pos={k for k,v in x.items() if v>0 and len(k)==4}
    assert pos<=allowed and len(pos)==8554
    print('full dual bound',bound,kinds,'forced zeros',len(zeros),'allowed',len(allowed))
    lookup={k:[relabel(k,p,pi) for p,pi in perms] for k in allowed if len(k)==4}
    assert all(x.get(j,0)==x.get(k,0) for k,maps in lookup.items() for j in maps)
    return eqs,profiles,allowed,pos,x,primal_cost,lookup,[p for p,pi in perms],list(cols)

from heapq import heappush,heappop

def add_scaled(dst,src,scalar):
    for k,v in src.items():
        w=dst.get(k,0)+scalar*v
        if w:dst[k]=w
        else:dst.pop(k,None)

def parametrise(eqs,allowed):
    # Dynamic, exact variable substitution in the entire system. Every pivot
    # is expressed as a function of later pivots and free parameters.
    by_col=defaultdict(set)
    data={}
    queue=[]
    for row in eqs:
        a={j:v for j,v in row.items() if j in allowed}
        if a:
            idx=len(data)
            data[idx]=a
            for j in a:by_col[j].add(idx)
            heappush(queue,(len(a),idx))
    subs=[]
    while queue:
        size,i=heappop(queue)
        if i not in data or len(data[i])!=size:continue
        row=data.pop(i)
        pivot=min(row,key=lambda j:(len(by_col[j]),j))
        for j in row:by_col[j].remove(i)
        p=row.pop(pivot)
        expr={j:-F(v,p) for j,v in row.items()}
        subs.append((pivot,expr))
        affected=by_col.pop(pivot)
        for t in affected:
            r=data[t]
            val=r.pop(pivot)
            for k,w in expr.items():
                if k not in r:by_col[k].add(t)
                z=r.get(k,0)+val*w
                if z:r[k]=z
                else:
                    del r[k]
                    by_col[k].remove(t)
            if r:heappush(queue,(len(r),t))
            else:del data[t]
    assert not data
    # Back substitution produces one exact formula in the free coordinates
    # for each pivot. All free coordinates here are independent real scalars.
    result={}
    for p,r in reversed(subs):
        v={}
        for k,m in r.items():
            add_scaled(v,result.get(k,{k:1}),m)
        result[p]=v
    assert len(subs)==len(result)
    return result

def project(v,allowed,subs):
    ans={}
    for k,m in v.items():
        if k in allowed:add_scaled(ans,subs.get(k,{k:1}),m)
    return ans

def label(group):
    b,z,_=group
    w=list(z)
    w.remove(b)
    if len(set(w))==4 and w.count(0) in (2,3):
        i=next(i for i in range(1,5) if i not in w)
        return (int(b!=0),i),F(w.count(0),3)
    return None,0

def check_image(eqs,profiles,allowed):
    subs=parametrise(eqs,allowed)
    # Check every original equality on the resulting symbolic parametrisation.
    assert all(not project(v,allowed,subs) for v in eqs)
    canonical={}
    varying=0
    for g,v in profiles.items():
        actual=project(v,allowed,subs)
        key,factor=label(g)
        if key is None:
            assert not actual
        else:
            assert actual
            scaled={k:m/factor for k,m in actual.items()}
            assert canonical.setdefault(key,scaled)==scaled
            varying+=1
    assert varying==80 and len(canonical)==8
    for j in (0,1):
        tot={}
        for i in (1,2,3,4):add_scaled(tot,canonical[j,i],1)
        assert not tot
    # Choose six free coordinates giving an invertible response matrix on
    # x1,x2,x3,y1,y2,y3. Compute the inverse by exact row operations.
    matrix=[(canonical[j,i].copy(),{3*j+i-1:F(1)}) for j in (0,1) for i in (1,2,3)]
    piv=[]
    for n,(row,rhs) in enumerate(matrix):
        assert row
        key=min(row,key=lambda k:(abs(row[k]),k))
        piv.append(key)
        coefficient=row[key]
        for r in (row,rhs):
            for k in r:r[k]=F(r[k],coefficient)
        for m,(other,d) in enumerate(matrix):
            if m==n or key not in other:continue
            val=-other[key]
            add_scaled(other,row,val)
            add_scaled(d,rhs,val)
    assert all([row.get(k,0) for k in piv]==[int(i==j) for j in range(6)]
               for i,(row,_) in enumerate(matrix))
    print('support',len(allowed),'equation rank',len(subs),'rank with profiles',len(subs)+6,
          'varying classes',varying)
    return subs,dict(zip(piv,[d for _,d in matrix])),canonical

def construct(subs,basis):
    # Six explicit directions at FIXED seventh-step probabilities and laws.
    dirs={k:r.copy() for k,r in basis.items()}
    for k,row in subs.items():
        vec={}
        for j,m in row.items():
            if j in basis:add_scaled(vec,basis[j],m)
        if vec:dirs[k]=vec
    return dirs

def average(dirs,lookup,maps):
    out=defaultdict(dict)
    for k,row in dirs.items():
        for h,p in zip(lookup[k],maps):
            for a,q in row.items():
                b,i=divmod(a,3)
                j=p[i+1]
                expr={3*b+j-1:F(1)} if j<4 else {3*b+t:F(-1) for t in range(3)}
                add_scaled(out[h],expr,q/24)
    return {k:d for k,d in out.items() if d}

def radius(eqs,profiles,pos,x,cost,groups,dirs):
    assert set(dirs)<=pos and all(len(k)==4 for k in dirs)
    def evaluate(row):
        out={}
        for k,m in row.items():
            if k in dirs:add_scaled(out,dirs[k],m)
        return out
    assert not evaluate(cost) and all(not evaluate(row) for row in eqs)
    r0=min(x[k]/sum(abs(v) for v in r.values()) for k,r in dirs.items())
    def norm8(d):
        total=F()
        for b in (0,1):
            z=sorted([d.get(3*b+t,0) for t in range(3)]+[0])
            total+=z[3]+z[2]-z[1]-z[0]
        return total
    r8=min(x[k]/norm8(r) for k,r in dirs.items())
    r=r0
    touched=0
    for g,row in profiles.items():
        diff=evaluate(row)
        lab,t=label(g)
        if lab is None:
            assert not diff
            continue
        j,i=lab
        expected={3*j+i-1:t} if i<4 else {3*j+h:-t for h in range(3)}
        assert diff==expected
        n,d=groups[g]
        touched+=5*n
        margin=min(336*d,F(68,3)-336*d)
        assert margin>0
        r=min(r,margin/sum(abs(v) for v in diff.values()))
        r8=min(r8,margin/norm8(diff))
    assert r>0
    print('directions touch',len(dirs),'positive masses and',touched,'terminal words')
    print('guaranteed closed box radius for x1,x2,x3,y1,y2,y3',r,'positivity radius',r0)
    print('guaranteed radius under all eight component bounds and two zero sums',r8)
    return r,r8

def facets(canonical,allowed,subs,x,lookup,maps,cols):
    a,b,c=(20,0,2,Y[26]),(26,0,2,Y[27]),(45,0,2,Y[9])
    assert [cols[j] for j in (3703,4797,8560)]==[a,b,c]
    for g,p in enumerate(maps):
        y={lookup[a][g]:F(123,112),lookup[b][g]:F(123,112)}
        z={lookup[c][g]:F(69,56)}
        i=p[1]
        assert sum(x.get(k,0)*v for k,v in y.items())==1
        assert sum(x.get(k,0)*v for k,v in z.items())==F(1,4)
        assert project(y,allowed,subs)==canonical[1,i]
        diff=canonical[0,i].copy()
        add_scaled(diff,canonical[1,i],-1)
        assert project(z,allowed,subs)==diff
    print('PASS 24 translations of both facet identities in unrestricted equality kernel')

def check_vertices(doc,mid,groups,eqs,profiles,x,cost,lookup,maps,cols):
    # Reconstruct the two raw solutions and every relabelling on the full
    # (unsymmetrised) coordinate set. Check the original profile maps.
    all_changes={}
    for name in ('same','different'):
        raw=load('constrained/vsol1-'+name+'.json')
        delta={cols[int(k)]:F(v) for k,v in raw.items()}
        assert len(delta)==len(raw) and all(0<=int(k)<len(cols) for k in raw)
        assert all(m and len(k)==4 and k in lookup for k,m in delta.items())
        for g,p in enumerate(maps):
            a=p[1]
            b=p[1] if name=='same' else p[2]
            d={lookup[k][g]:v for k,v in delta.items()}
            assert len(d)==len(delta) and all(x.get(k,0)+v>=0 for k,v in d.items())
            all_changes.setdefault((a,b),d)
    assert len(all_changes)==16
    touched=set()
    by_id=defaultdict(list)
    for i,row in enumerate(mid):
        for h,nb in row[2].items():
            for j,prob in nb.items():by_id[j].append((i,h,prob))
    for (a,b),d in all_changes.items():
        def evaluate(row):
            return sum(m*d[k] for k,m in row.items() if k in d)
        assert not evaluate(cost) and all(not evaluate(row) for row in eqs)
        for group,row in profiles.items():
            value=evaluate(row)
            lab,t=label(group)
            if lab is None:
                assert value==0
            else:
                j,i=lab
                exp=4*int(i==a)-1
                if j==0:exp+=int(i==b)-F(1,4)
                assert value==t*exp
            assert 0<=336*groups[group][1]+value<=F(68,3)
        touched.update((k[0],k[1]) for k in d)
    collisions={j:n for j,n in by_id.items() if len(n)>1 and any((i,h) in touched for i,h,prob in n)}
    print('PASS 16 full vertex checks; changed (state,branch) pairs',len(touched),
          'shared destination collisions',len(collisions),'all branches',sorted(touched))
    assert not collisions and len(touched)==32
    # In each (i,b) row, every residual old part misses some incoming symbol
    # throughout the union of the 16 supports and the reference. Thus a convex
    # combination cannot gain any extra preparation after merging branches.
    support={k for k,m in x.items() if m and len(k)==4}
    for d in all_changes.values():support.update(k for k,m in d.items() if m>0)
    residual=defaultdict(set)
    for i,b,c,v in support:
        if c>=0:residual[i,b,old(c,index[v])].add(c)
    assert all(len(s)<5 for s in residual.values())
    assert all(len(mid[i][2][b])==1 for i,b in touched)
    print('PASS common missing symbol for all',len(residual),'residual old parts')
    return all_changes,touched

def replay_vertices(doc,mid,groups,x,changes,touched):
    # The incoming state, the entire transition table, and all stopping laws
    # through step 7 remain byte-for-byte unchanged as Python dictionaries.
    # The only updates are to the following individually addressed last rows.
    from contextlib import redirect_stdout
    from io import StringIO
    by_dest={next(iter(mid[i][2][b])):(i,b) for i,b in touched}
    assert len(by_dest)==32
    def conditional_rows(d):
        parts=defaultdict(Counter)
        pre=Counter()
        for k in set(x)|set(d):
            if len(k)!=4:continue
            i,b,c,v=k
            if (i,b) not in touched:continue
            m=x.get(k,0)+d.get(k,0)
            assert m>=0
            if not m:continue
            if c==-2:
                for h in A:parts[i,b][h,index[tuple(sorted(v+(h,)))]]+=m
                pre[i,b]+=m
            else:parts[i,b][c,index[v]]+=m
        out={}
        for j,(i,b) in by_dest.items():
            denom=56*mid[i][2][b][j]
            assert common(parts[i,b])==pre[i,b] and denom>0
            row={'skip':{},'read':[{} for _ in A]}
            for (c,y),val in parts[i,b].items():
                where=row['skip'] if c<0 else row['read'][c]
                where[str(y)]=str(val/denom)
            out[j]=row
        return out
    assert all(r==doc['layers'][2][j] for j,r in conditional_rows({}).items())
    updated=set()
    law_tables={}
    for (a,b),d in changes.items():
        last=doc['layers'][2].copy()
        law_tables[a,b]=conditional_rows(d)
        for j,r in law_tables[a,b].items():
            if last[j]!=r:updated.add(j)
            last[j]=r
        candidate={'k':5,'layers':doc['layers'][:2]+[last]}
        with redirect_stdout(StringIO()):
            _,_,out,losses=replay(candidate)
        assert max(losses)==F(17,252) and sum(k*v for k,v in losses.items())/5**8==F(48,15625)
        assert set(out)==set(groups)
        for g,(freq,gap) in groups.items():
            lab,t=label(g)
            diff=F(0)
            if lab is not None:
                j,i=lab
                diff=t*(4*int(i==a)-1+(int(i==b)-F(1,4) if j==0 else 0))
            assert out[g]==[freq,gap+diff/336]
    assert len(updated)<=32
    print('PASS full replay of all 16 machines at width 1037, changed terminal indices',sorted(updated))
    return law_tables

def main():
    orig=load('exact/data/machine179.json')
    doc=load('constrained/horizon.json')
    assert orig['layers'][0]==doc['layers'][0]
    assert len(orig['layers'][1])==len(doc['layers'][1])==179
    assert all(r[k]==s[k] for r,s in zip(orig['layers'][1],doc['layers'][1]) for k in ('skip','read'))
    mid,final,groups,losses=replay(doc)
    assert max(losses)==F(17,252) and sum(k*v for k,v in losses.items())/5**8==F(48,15625)
    eqs,profiles,allowed,pos,x,cost,lookup,maps,cols=derive_face(orig,mid,final,groups)
    subs,_,canonical=check_image(eqs,profiles,allowed)
    facets(canonical,allowed,subs,x,lookup,maps,cols)
    changes,touched=check_vertices(doc,mid,groups,eqs,profiles,x,cost,lookup,maps,cols)
    subs,basis,_=check_image(eqs,profiles,pos)
    dirs=construct(subs,basis)
    radius(eqs,profiles,pos,x,cost,groups,dirs)
    sym=average(dirs,lookup,maps)
    r,r8=radius(eqs,profiles,pos,x,cost,groups,sym)
    replay_vertices(doc,mid,groups,x,changes,touched)
    print('PASS')

if __name__=='__main__':main()
