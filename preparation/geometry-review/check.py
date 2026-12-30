"""Small exact checks for the three-symbol frontier. Python 3.9+, no imports from the project."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce, lru_cache
from itertools import product, permutations, combinations
from math import prod, factorial
from operator import and_

J = range(3)
ALL = tuple(permutations(J))
E = tuple(((i+1)%3, (i+2)%3) for i in J)
E += tuple((b,a) for a,b in E)
INC = [tuple(j for j,e in enumerate(E) if e[s] == i) for s in (0,1) for i in J]
N = 4
UP = (1,1,1,0,0,0)
DOWN = UP[::-1]
PEAK = [tuple(int(j%3!=i) for j in range(6)) for i in J]
CORNER = [UP, DOWN] + PEAK

def cost(t,w):
    return sum(a*b for a,b in zip(t,w))

def admissible(t,n):
    return min(t) >= 0 and all(t[j]+t[k]>=n for j,k in INC)

def triangle(i,a,b):
    return tuple(a*x+b*y+(N-a-b)*z for x,y,z in zip(UP,DOWN,PEAK[i]))

def geometry():
    faces = [{triangle(i,a,b) for a in range(N+1) for b in range(N+1-a)} for i in J]
    front = set.union(*faces)
    minimal = set()
    ok = 0
    for t in product(range(N+2), repeat=6):
        if not admissible(t,N):
            continue
        ok += 1
        for i in J:
            if t[i]!=min(t[:3]):
                continue
            a = min(t[i],N)
            b = min(N-a,t[3+i])
            p = triangle(i,a,b)
            assert all(x<=y for x,y in zip(p,t))
        if not any(admissible(t[:j]+(t[j]-1,)+t[j+1:],N) for j in range(6)):
            minimal.add(t)
    assert minimal == front and len(front) == 35
    covers = [t for t in product((0,1), repeat=6) if admissible(t,1)]
    for w in product(range(4), repeat=6):
        m = sum(w)-max(sum(w[:3]),sum(w[3:]),*(w[i]+w[i+3] for i in J))
        assert m == min(cost(t,w) for t in covers)
        expected = set()
        for i in J:
            for a in range(N+1):
                for b in range(N+1-a):
                    if all(z==0 or cost(u,w)==m for z,u in zip((a,b,N-a-b),(UP,DOWN,PEAK[i]))):
                        expected.add(triangle(i,a,b))
        assert expected == {t for t in front if cost(t,w)==m*N}
    print('geometry budgets', (N+2)**6, 'feasible',ok,'minimal',len(front),'covers',len(covers),'weights',4**6)
    return front

def counts(w):
    return tuple(w.count(i) for i in J)

def delta(q,x,d=1):
    return tuple(t+d*(j==x) for j,t in enumerate(q))

U = (1,1,1)
G = [delta(U,j,-1) for j in J]

@lru_cache(None)
def law(past):
    # Enumerate labelled positions. Recover common skip and old-part read measures.
    laws = [Counter(counts(y) for y in combinations(past+(c,),3)) for c in J]
    sk = reduce(and_,laws)
    rd = [Counter({delta(y,c,-1):n for y,n in (law-sk).items()}) for c,law in enumerate(laws)]
    assert all(min(w)>=0 for r in rd for w in r)
    return sk,rd,reduce(and_,rd)

def early(prefix):
    states = {((),counts(prefix[:3])):1}
    for t,x in enumerate(prefix[3:],1):
        next_states,sk,rd,prep = [Counter() for _ in range(4)]
        for (history,q),mass in states.items():
            skip = mass*(t+int(q==U))
            sk[q] += skip
            next_states[history+(None,),q] += skip
            for i,k in enumerate(q):
                if not k or (q==U and i==x):
                    continue
                old = delta(q,i,-1)
                rd[old] += k*mass
                next_states[history+(x,), delta(old,x)] += k*mass
                if q!=U:
                    prep[old] += k*mass
        s,r,p = law(prefix[:2+t])
        for got,want in ((sk,s),(rd,r[x]),(prep,p)):
            assert got==Counter({k:factorial(t)*v for k,v in want.items()})
        states = next_states
    out = Counter()
    for (h,q),n in states.items():
        out[h] += n
    a,b = prefix[3:]
    assert out==Counter({(None,None):6,(a,None):4,(None,b):4,(a,b):6})

def single(t,v,side):
    sk = Counter({delta(delta(U,v),i,-1):1 for i in J if i!=v})
    prep = Counter({counts((v,v)):1})
    rd = [prep.copy() for c in J]
    idx = [j for j,e in enumerate(E) if e[side]==v]
    for c in J:
        if c==v:
            for j in idx:
                rd[c][G[j%3]] += Q(t[j],sum(t[k] for k in idx))
        else:
            rd[c][G[3-v-c]] += 1
        assert sum(rd[c].values())+sum(sk.values())==4
    assert reduce(and_,rd)==prep
    return sk,rd,prep

def terminal(front):
    runs = 0
    for pi in ALL:
        for a,b in product(J, repeat=2):
            past = pi+(a,b)
            early(past)
            sk,rd,ideal = law(past)
            for t in front:
                sa,ra,pa = single(t,a,0)
                sb,rb,pb = single(t,b,1)
                known_s = sk.copy()
                known_s.subtract(Counter({U:4})+sa+sb)
                assert min(known_s.values())>=0
                known_r = []
                for c in J:
                    rest = rd[c].copy()
                    rest.subtract(Counter({G[i]:1 for i in J if i!=c})+ra[c]+rb[c])
                    assert min(rest.values())>=0 and sum(rest.values())+sum(known_s.values())==6
                    known_r.append(rest)
                    runs += 1
                prepared = pa+pb+reduce(and_,known_r)
                assert not (prepared-ideal)
                loss = sum(ideal.values())-sum(prepared.values())
                assert loss == (4 if a==b else Q(t[E.index((a,b))],N))
    print('terminal cases',runs,'orders',len(ALL),'profiles',len(front))

def iid(n):
    checked = strict = tie = 0
    for a in range(n+1):
        for b in range(n-a+1):
            p = (a,b,n-a-b)
            base = 0
            weights = {pi:[0]*6 for pi in ALL}
            for w in product(J, repeat=5):
                mass = prod(p[i] for i in w)
                if counts(w[:4])==delta(U,w[4]):
                    base += 2*(1+int(w[:3] in weights))*mass
                if w[:3] in weights and w[3]!=w[4]:
                    weights[w[:3]][E.index(w[3:])] += mass
            best = base + sum(min(cost(v,w) for v in CORNER) for w in weights.values())
            universal = base + sum(cost(UP,w) for w in weights.values())
            pairs = [p[i]*p[j] for i,j in E[:3]]
            S,R,m,H = sum(x*x for x in p),sum(pairs),max(pairs),prod(p)
            assert best==6*H*(6*S+min(R,2*(R-m)))
            assert universal-best==6*H*max(2*m-R,0)
            assert Q(best,20*n**5)<=Q(universal,20*n**5)<=Q(7,270)
            assert (Q(best,20*n**5)==Q(7,270)) == (len(set(p))==1)
            assert (universal==best) == (H==0 or 2*m<=R)
            strict += best<universal
            tie += H>0 and 2*m==R
            checked += 1
    print('iid denominator',n,'distributions',checked,'strict',strict,'threshold ties',tie)

if __name__ == '__main__':
    assert __debug__
    terminal(geometry())
    iid(30)
    print('PASS')
