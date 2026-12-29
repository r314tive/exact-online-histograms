"""Cross-check terminal loss backwards, unpack every ordered terminal past."""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
CLOCK = HERE


def common_mass(measures, k):
    return sum((min(d.get(u,0) for d in measures)
                for u in combinations_with_replacement(range(k), k-1)), Q())


def strip(word, i):
    w = list(word)
    w.remove(i)
    return tuple(w)


@cache
def complete_past(w,k):
    total = comb(k+3,3)
    tables = []
    for i in range(k):
        a = w + (i,)
        tables.append(Counter(tuple(sorted(a[l] for l in range(k+3) if l not in skip))
                              for skip in combinations(range(k+3),3)))
    common = tables[0].copy()
    for t in tables[1:]:
        common &= t
    stripped = [{strip(y,i): v for y,v in (t-common).items()} for i,t in enumerate(tables)]
    return common_mass(stripped,k)/total


def reject_simple_elimination(L):
    # A row written as a convex combination of other fixed rows needs support
    # coverage by rows whose supports are contained in its own.
    supports = [frozenset((f,i,y) for f,x in row.items()
                          for i,m in enumerate(x if type(x)==list else [x]) for y in m)
                for row in L]
    for i,A in enumerate(supports):
        cover = set()
        for j,B in enumerate(supports):
            if i != j and B <= A:
                cover.update(B)
        if cover == A:
            raise ValueError("coverage possible",i)


def expect(row,i,values):
    return sum((Q(v)*values[int(j)] for d in (row['next_skip'],row['next_read'][i])
                for j,v in d.items()),Q())


def gaps(obj):
    k, (A,B,C) = obj['k'],obj['layers']
    for L in (A,B,C):
        reject_simple_elimination(L)
    # Even if the split of transition mass into skip and read is irrelevant,
    # only the unions below can support the observable successor laws.
    for L in (A,B):
        reject_simple_elimination([dict(read=r['read'],skip=r['skip'],
            successor=[r['next_skip']|m for m in r['next_read']]) for r in L])
    idx = list(combinations_with_replacement(range(k), k))
    last = [common_mass([{strip(idx[int(y)],i): Q(v) for y,v in row.items()}
                         for i,row in enumerate(r['read'])],k) for r in C]
    values = {}
    for b in range(k):
        penultimate = [expect(r,b,last) for r in B]
        for j,r in enumerate(A):
            for a in range(k):
                values[(idx[j],a,b)] = expect(r,a,penultimate)
    cache_init = {w: tuple(sorted(w)) for w in product(range(k),repeat=k)}
    result = {}
    for w in product(range(k),repeat=k+2):
        result[w] = complete_past(tuple(sorted(w)),k) - values[(cache_init[w[:k]],*w[k:])]
    return result


def pack(w):
    return ''.join(map(str,w))


def detail(g,k):
    counts = Counter(g.values())
    top = max(counts)
    pos = {}
    for w,v in g.items():
        z = tuple(sorted(w))
        if z not in pos:
            pos[z] = [w,w]
        lo,hi = pos[z]
        if v < g[lo]:
            pos[z][0] = w
        if v > g[hi]:
            pos[z][1] = w
    lo,hi = max(pos.values(),key=lambda x:g[x[1]]-g[x[0]])
    flip = lambda w:w[:-2]+(w[-1],w[-2])
    s = max(g, key=lambda w:g[w]-g[flip(w)])
    return dict(counts_by_gap_including_final_letter={str(d):counts[d]*k for d in sorted(counts)},
                same_counts={pack(u):str(g[u]) for u in (lo,hi)},
                swap_last_two_past_letters={pack(u): str(g[u]) for u in (s,flip(s))} if g[s]!=g[flip(s)] else {},
                worst=str(top),mean_uniform=str(sum(g.values())/len(g)),
                rows_with_possible_simple_eliminations=0)


def main():
    import sys
    sys.path.insert(0,str(HERE))
    from coupling import run
    report = run()
    out = {'checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
    saved = {}
    for n,row in report['machines'].items():
        raw = (CLOCK/(n+'.json')).read_bytes()
        if sha256(raw).hexdigest()!=row['sha256']:
            raise ValueError("candidate changed")
        g = gaps(json.loads(raw))
        k = row['k']
        out[n] = detail(g,k)
        if (str(max(g.values()))!=row['worst_sum'] or list(g.values()).count(max(g.values()))*k!=row['maximizers']
                or len(set(g.values()))!=row['distinct_total_losses']
                or g[tuple(map(int,row['example']['word'][:-1]))] != Q(row['worst_sum'])):
            raise ValueError("backward disagreement",n)
        if k==5:
            saved[n] = g
    for a,b in combinations(saved,2):
        cnt = Counter()
        for w,v in saved[a].items():
            u = saved[b][w]
            cnt['lower' if v<u else 'higher' if v>u else 'equal'] += 5
        out[a+'_vs_'+b] = dict(cnt)
    patterns = Counter()
    for w,v in saved['single181'].items():
        u = saved['weighted181'][w]
        if v != u:
            patterns[pack(sorted(w[:5]))+'|'+pack(w[5:])+'|*'] += 5
            if (v,u) != (Q(2,63),Q(10,441)):
                raise ValueError("unexpected loss pair",w,v,u)
    out['single_to_weighted_2_63_to_10_441'] = dict(patterns)
    if not __debug__: raise SystemExit("Enable assertions")
    assert len(patterns) == 5 and set(patterns.values()) == {300}
    all5 = 5**8
    for j in range(5):
        s=(j+1)%5
        a=sorted([j]+[x for x in range(5) if x!=s])
        assert patterns[pack(a)+'|'+pack([s,j])+'|*'] == 300
    for w in saved['single181']:
        assert saved['weighted181'][w] <= saved['single181'][w] <= saved['machine179'][w]
    def at(k,word):
        return saved[k][tuple(map(int,word[:-1]))]
    assert at('machine179','00123400')==Q(17,252)
    assert at('machine179','00123040')==Q(5,336)
    assert at('single181','00234100')==Q(2,63)
    assert at('weighted181','00234100')==Q(10,441)
    assert all(len(m)*5==all5 for m in saved.values())
    print(json.dumps(out,indent=2))
    print("PASS prepared branches, ordered pasts and exact comparisons")


if __name__ == '__main__':
    main()
