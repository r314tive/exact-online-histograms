"""Audit the fixed-decoder claim. Python 3.9+, no LP software, no project imports."""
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
    assert doc['k']==5 and [len(x) for x in doc['layers']]==[126,179,176]
    first,mid,final = [[parse(r,n) for r in l] for l,n in zip(doc['layers'],(179,176,0))]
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
                envelope=F(1+int(len(set(x))==5),63) if tuple(sorted(w))==tuple(sorted((*A,b))) else 0
                assert loss>=envelope
                rec=groups.setdefault(key,[0,0,loss])
                assert rec[2]==loss
                rec[0]+=X[x]
                rec[1]=max(rec[1],envelope)
                losses[loss]+=5*X[x]
    assert len(reached)==179 and len(last)==176 and sum(losses.values())==5**8
    print("groups",len(groups),"peak",max(losses),"mean",sum(v*n for v,n in losses.items())/5**8)
    return mid,final,groups,losses

def tagorder(tag):
    c,y=tag
    if c<0:
        return (0,y)
    return (1,old(c,y),c)

def certify(mid,final,groups):
    names=('peak','mean','free')
    dual=[]
    for name in names:
        data=load('constrained/claim-'+name+'.json')
        d={int(k):F(v) for k,v in data.items()}
        assert len(d)==len(data) and all(v and k>=0 for k,v in d.items())
        dual.append(d)
    top=F(68,3)
    T=('T',)
    x={T:top}
    costs=[Counter({T:1}),Counter(),Counter()]
    used=[Counter() for _ in names]
    bounds=[0]*len(names)
    by_type=[Counter() for _ in names]
    n=0
    def add(kind,coeff,rhs,ineq=False,mean_only=False):
        nonlocal n
        lhs=sum(v*x.get(j,0) for j,v in coeff.items())
        assert (lhs<=rhs if ineq else lhs==rhs), (n,kind,lhs,rhs)
        for t in range(len(names)):
            v=dual[t].get(n,0)
            if not v: continue
            assert not mean_only or t==1
            by_type[t][kind]+=1
            if ineq:
                assert v<0 and lhs==rhs
                if kind=='pointwise':
                    assert env==0  # No use of the paper's pointwise theorem.
                if kind=='peak':
                    assert n==5968 and t!=2
                    assert b==0 and z==(0,0,0,1,2,3,4) and freq==360
                    assert v==(-1 if t==0 else -5400)
                if kind=='cap':
                    assert n==21522 and v==-5400
            bounds[t]+=v*rhs
            for j,a in coeff.items():
                used[t][j]+=v*a
        n+=1
    # A missing answer event excludes a transition only where a strictly
    # positive source state and the given branch would otherwise supply it.
    forbidden = defaultdict(set)
    universe = set().union(*(row.keys() for row,_,_,_ in final))
    for b,z,mu in groups:
        zero = universe.difference(demand(z)[0])
        for i,m in mu:
            assert m>0
            forbidden[i,b].update(zero)
            forbidden[i,-1].update(zero)
    assert len(forbidden)==179*6
    cols=defaultdict(list)
    no_mass=blocked=0
    for i,row in enumerate(mid):
        for a in range(-1,5):
            prob=row[3] if a<0 else 1-row[3]
            if not prob:
                no_mass+=len(final)
                continue
            for j,(resp,pr,_,_) in enumerate(final):
                if not forbidden[i,a].isdisjoint(resp):
                    blocked+=1
                    continue
                key=i,a,j
                cols[i,a].append(key)
                x[key]=56*row[2][a].get(j,0)
            assert set(row[2][a]).issubset({k[2] for k in cols[i,a]})
            add('mass',{k:1 for k in cols[i,a]},56*prob)
    assert len(x)-1+no_mass+blocked==179*6*176
    print('branch equations',n,'variables incl T',len(x),'zero branch',no_mass,'blocked',blocked)
    offset=0
    for (b,z,mu),(freq,env,loss) in groups.items():
        wanted,best=demand(z)
        P={}
        joint=defaultdict(dict)
        for i,m in mu:
            for a in (-1,b):
                for key in cols[i,a]:
                    resp,pr,_,_=final[key[2]]
                    for tag,v in resp.items():
                        joint[tag][key]=6*m*v
                    if pr: P[key]=6*m*pr
        assert set(joint)==set(wanted)
        # Match the sparse certificate's zero-based row IDs. Keep all distinct
        # joint equalities for this group, then the two preparation constraints.
        seen=set()
        for tag in sorted(wanted,key=tagorder):
            lhs=joint[tag]
            rhs=6*wanted[tag]
            signature=frozenset(lhs.items()),rhs
            if signature not in seen:
                add('law',lhs,rhs)
                seen.add(signature)
        assert 6*best-sum(v*x[k] for k,v in P.items())==336*loss
        # Weaken all pointwise rows to the elementary common-mass bound.
        # Positive-envelope rows must have zero multipliers (checked above).
        add('pointwise',P,6*best,True)
        epi={k:-p for k,p in P.items()}
        epi[T]=-1
        add('peak',epi,-6*best,True)
        for k,p in P.items():
            costs[1][k]-=freq*p
        offset+=freq*6*best
    print("rows before cap",n,"mean multiplier of cap",dual[1].get(n,0),"offset",offset)
    add('cap',{T:1},top,True,True)
    costs[2]=costs[1]
    for t in range(len(names)):
        assert max(dual[t])<n-int(t!=1)
        assert set(used[t]).issubset(x) and set(costs[t]).issubset(x)
        residual={j:costs[t][j]-used[t][j] for j in x}
        assert min(residual.values())>=0
        assert not any(residual[k] and v for k,v in x.items())
        assert sum(costs[t][k]*v for k,v in x.items())==bounds[t]
        print(names[t],by_type[t],"nonzero slacks",sum(bool(v) for v in residual.values()),
              "raw bound",bounds[t],"slack T",residual[T])
    assert bounds[1]==bounds[2]
    assert bounds[0]/336==F(17,252)
    assert (bounds[1]+offset)/(336*5**7)==F(358,109375)

def main():
    orig=load('exact/data/machine179.json')
    new=load('constrained/a1mean.json')
    assert orig['layers'][0]==new['layers'][0] and orig['layers'][2]==new['layers'][2]
    base,_,g0,L0=replay(orig)
    mid,final,g,L=replay(new)
    assert all(r[:2]==s[:2] for r,s in zip(mid,base))
    assert list(g)==list(g0) and all(g[t][:2]==g0[t][:2] for t in g)
    assert max(L0)==max(L)==F(17,252)
    assert sum(v*n for v,n in L0.items())/5**8==F(54,15625)
    assert sum(v*n for v,n in L.items())/5**8==F(358,109375)
    print("terminal better/same/worse", [5*sum(g[t][0] for t in g if cmp(g[t][2],g0[t][2]))
            for cmp in (F.__lt__,F.__eq__,F.__gt__)])
    better=load('constrained/better179.json')
    assert all(orig['layers'][i]==better['layers'][i] for i in (0,2))
    loc,_,g1,L1=replay(better)
    assert list(g1)==list(g) and g1==g and L1==L
    assert all(g[t][2]<=g0[t][2] for t in g)
    assert 5*sum(g[t][0] for t in g if g[t][2]<g0[t][2])==3600
    assert all((g0[t][2],g[t][2])==(F(5,126),F(5,252)) for t in g if g[t][2]<g0[t][2])
    assert L[max(L)]==1800
    changes=[]
    for i,(before,after) in enumerate(zip(base,loc)):
        assert before[:2]==after[:2] and before[3]==after[3]
        for b in range(-1,5):
            if before[2][b]==after[2][b]: continue
            changes.append((i,b))
            delta=Counter(after[2][b])
            delta.subtract(before[2][b])
            assert sum(delta.values())==0
            combined=Counter()
            for j,m in delta.items():
                for tag,p in final[j][0].items():
                    combined[tag]+=m*p
            assert not any(combined.values())
            assert sum(m*final[j][1] for j,m in delta.items())==F(10,252)
    assert changes==[(119,1),(129,2),(132,3),(141,4)]
    print("changed branch rows in better179",changes)
    certify(mid,final,g)
    print("PASS")

if __name__=="__main__":
    main()
