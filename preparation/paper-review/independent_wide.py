"""Audit the unbounded final layer claim. Python 3.9+, no LP software, no project imports."""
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

def check_full_duals(orig,mid,final,groups,verbose=False):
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
    def sparse(name):
        d=load('constrained/wide-'+name+'.json')
        nums={int(j):F(v) for j,v in d.items()}
        assert len(d)==len(nums) and all(j>=0 and v for j,v in nums.items())
        return nums
    primal=sparse('primal')
    compact={}
    for k in cols:
        if len(k)==1 and k!=T: continue
        if k!=T and not mid[k[0]][2][k[1]]:continue
        j=compact.setdefault(orbit[k],len(compact))
        assert primal.get(j,0)==x.get(k,0)
    assert max(primal)<len(compact)
    dual=[sparse(t) for t in ('peak','mean')]
    objective=[Counter({T:1}),Counter()]
    cert=[[],[]]
    totals=[F(0),F(0)]
    rows=set()
    row_count=0
    ids={}
    kinds=[Counter(),Counter()]
    def add(kind,meta,lhs,rhs):
        nonlocal row_count
        row_count+=1
        # Encode equalities, P>=0/P<=best, and -P-T<=-best distinctly.
        lower=0 if kind=='common' else None if kind=='peak' else rhs
        value=sum(v*x.get(k,0) for k,v in lhs.items())
        assert (lower is None or value>=lower) and value<=rhs
        canonical=(lower,rhs,frozenset(lhs.items()))
        rows.add(canonical)
        aggregated=Counter()
        for k,v in lhs.items():aggregated[orbit[k]]+=v
        reduced=(lower,rhs,frozenset((j,v) for j,v in aggregated.items() if v))
        if reduced in ids:return
        j=ids[reduced]=len(ids)
        for t in (0,1):
            mul=dual[t].get(j,0)
            if not mul:continue
            if verbose and not t: print('ACTIVE',j,mul,kind,meta,'rhs',rhs)
            edge=rhs if mul<0 else lower
            assert edge is not None and value==edge
            totals[t]+=mul*edge
            cert[t].append((mul,canonical))
            kinds[t][kind]+=1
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
        for k,v in prep.items():objective[1][k]-=n*v
        offset+=n*6*best
    print('full rows',row_count,'distinct rows',len(rows),'orbits of variables',len(set(orbit.values())),
          'compressed rows',len(ids),'offset',offset)
    assert row_count==59939 and len(ids)==3508 and offset==15524250
    for t in (0,1):
        assert len(cert[t])==len(dual[t])
        # Every transformed row is checked as an actual valid full inequality,
        # regardless of whether a quotient argument is used in the paper.
        residual=Counter({k:24*v for k,v in objective[t].items()})
        for (p,pi) in perms:
            for mul,(lo,hi,lhs) in cert[t]:
                translated=frozenset((relabel(k,p,pi),v) for k,v in lhs)
                assert (lo,hi,translated) in rows
                for k,v in translated:residual[k]-=mul*v
        assert min(residual.values())>=0
        assert all(not v or not x.get(k,0) for k,v in residual.items())
        assert totals[t]==sum(v*x.get(k,0) for k,v in objective[t].items())
        print(('peak','mean')[t],len(cert[t]),kinds[t],totals[t],sum(bool(v) for v in residual.values()))
    assert totals[0]/336==F(17,252)
    assert (totals[1]+offset)/(336*5**7)==F(48,15625)

def peak_assumptions(orig):
    # Nine six-letter prefixes suffice. Test the required column sharing.
    rows=[parse(r,179) for r in orig['layers'][0]]
    def reach(w):
        return step(rows,{index[tuple(sorted(w[:5]))]:1},w[5])
    u=tuple(A)
    pairs={1:(44,46),2:(33,35),3:(26,28),4:(20,22)}
    assert all(reach(u+(r,))[75]==F(1,3) for r in A)
    expect={75:F(1,3)}
    for i,(j,k) in pairs.items():
        w=tuple(sorted((0,0)+tuple(v for v in A if v!=i)))
        mu=reach(w)
        assert i not in w and mu[j]>0 and mu[k]>0
        expect[j]=F(41,336)
        expect[k]=F(15,336)
    assert reach(u+(0,))==expect
    # Extra classes with the identical six-letter state distribution.
    count=sum(X[x] for x in Y for a in A if reach(x+(a,))==expect)
    assert count==360
    # Demand numbers in the analytic bound, computed by position enumeration.
    def drop(*ii):return tuple(j for j in A if j not in ii)
    def val(z,c,v):
        y=tuple(sorted(v+((c,) if c>=0 else ())))
        return demand(tuple(sorted(z)))[0].get((c,index[y]),0)
    w=u+(0,)
    assert sum(m for (c,y),m in demand(w)[0].items() if c<0)==7
    z=w+(0,)
    assert demand(z)[1]==30 and sum(m for (c,y),m in demand(z)[0].items() if c<0)==22
    assert val(z,-1,u)==4
    for i in A:
        assert val(u+(i,i),-1,u)==4
        for c in A:
            assert val(u+(i,i),c,drop(i))==int(c!=i)
            assert val(z,c,drop(i))==(3-int(c==i) if i else int(c!=i))
        if i==0:continue
        assert val(w+(i,),-1,drop(i)+(0,))==1 and val(w+(i,),i,drop(i))==0
        for j in range(1,5):
            if i==j:continue
            for c in A:assert val(w+(i,),c,drop(i,j)+(0,))==1
    print('PASS analytic assumptions, forced peak on',5*count,'terminal inputs')

def main():
    orig=load('exact/data/machine179.json')
    peak_assumptions(orig)
    doc=load('constrained/horizon.json')
    assert orig['layers'][0]==doc['layers'][0]
    assert len(orig['layers'][1])==len(doc['layers'][1])==179
    assert all(r[k]==s[k] for r,s in zip(orig['layers'][1],doc['layers'][1]) for k in ('skip','read'))
    mid,final,groups,losses=replay(doc)
    assert max(losses)==F(17,252) and sum(k*v for k,v in losses.items())/5**8==F(48,15625)
    check_full_duals(orig,mid,final,groups)
    print('PASS')

if __name__=='__main__':main()
