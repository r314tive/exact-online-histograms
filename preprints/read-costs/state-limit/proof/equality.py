"""Equality in the first-layer lower bound. All loops use exact integers."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import profile_compare as pc

V = pc.V
rows = pc.rows
# A vertex is a single bit. Use a permutation of the four bits on
# all rows, rectangles and ordered correction pairs simultaneously.
renamings = [tuple(sum(p[i] for i,x in enumerate(V) if b&x) for b in range(16))
             for p in permutations(V)]


def rename(item,p):
    L,st = item
    new_tags = {p[t]:p[u] for t,u in zip(V,L)}
    return tuple(new_tags[x] for x in V), tuple(sorted((p[d],p[t]) for d,t in st))


def signature(item):
    L,st = item
    return ''.join(format(u,'x') for u in L)+' '+' '.join(f'{d:x}{t:x}' for d,t in st)


def eligible(st,b):
    return {k for k,(d,t) in enumerate(st) if not d&~b and not b&~t}


def census():
    cases = pc.enumerate_covers(14, pair_incidence=True)
    assert len(cases)==len(set(cases))==1311
    assert all(2*len(st)+sum(u.bit_count() for u in L)==14 for L,st in cases)
    print('charge 14, number of group states, cover, pinning, interval, comparison')
    for d in range(4,8):
        print(d,*(pc.counts[(d,14),t] for t in ('cover','pinned','interval','survives')))
    kept = set()
    for L,st in cases:
        # Without a tag meeting the row, the group's mean skip rate must be 2/7.
        if all(any(u&b for u in L) or any(st[k][0] for k in eligible(st,b))
               for b in rows):
            kept.add((L,st))
    assert len(kept)==516
    hist=Counter(min(rename(item,p) for p in renamings) for item in kept)
    for item,size in hist.items():
        orbit = {rename(item,p) for p in renamings}
        assert orbit<=kept and len(orbit)==size
    assert len(hist)==38
    print('after the skip-rate test',len(kept), 'labelled choices,',len(hist),'orbits')
    return sorted(hist.items())


# Explicit small cases treated in the text, indexed by sorted orbit representative.
special = {
    0: '0000 03 0d 17 2e 46 8b 8c',
    1: '0000 07 0b 0d 1f 26 4c 8a',
    2: '0000 07 0b 0d 1f 2e 4e 8e',
    3: '0003 0b 0d 0e 33 47 8f',
    9: '0012 05 0a 0f 33 4e 8d',
    14:'0084 03 0d 0e 1d 2f cc',
    15:'0084 03 0d 0e 1f 2f cc',
    18:'0084 0d 0e 0f 13 23 cc',
}


def transfer(n,item,bad):
    L,st = item
    tag = dict(zip(V,L))
    assert len(set(st))==len(st)
    assert all(sum(d==j for d,t in st)<=1 for j in V)
    E = {b:eligible(st,b) for b in rows}
    empty = {k for k,(d,t) in enumerate(st) if not d}
    gaps = {j for j in V if not E[j]-empty}

    def suppliers(b,t):
        assert not b&(t|tag[t])
        return {k for k in E[b] if not st[k][1]&t}

    def carrying(b,j):
        return {k for k in E[b] if st[k][0]&j}

    for mask in range(1<<len(st)):
        zero = {k for k in range(len(st)) if mask&(1<<k)}
        if any(st[k]==(0,15) for k in zero):
            continue
        if not all(S-zero for S in E.values()):
            continue
        if not all(E[j]&zero for j in gaps):
            continue
        for j in V:
            if not (E[j]&zero&empty and (E[j]&zero)-empty):
                continue
            bad.add((n,j))
            if n in (3,14,15):
                a,b,t = {(3,8):(1,9,2), (14,1):(4,5,2),
                         (15,1):(1,5,2), (15,2):(2,6,1)}[n,j]
                only = E[a]-zero
                assert len(only)==1 and only==E[b]-zero==suppliers(a,t)
                assert only<=suppliers(b,t)
                # Other suppliers have no subtracted skip term.
                assert all(st[k][0]!=st[k][1] for k in suppliers(b,t)-only)
            elif n==9:
                k,m = {4:(2,1),8:(1,2)}[j]
                b = j|k
                f = {st.index((0,15))}
                q = carrying(j,j)
                assert len(q)==1 and E[b]==f|q
                assert E[b]-zero==E[k]-zero==E[j]-zero==f
                assert suppliers(b,m)==suppliers(j,m)==carrying(b,j)==q
                assert not carrying(k,k) and not carrying(b,k)
                assert not carrying(j|m,j)
            elif n==18:
                assert all(not tags&3 for tags in L)
                assert all(st[k][0]!=st[k][1] for b in (1,2,3) for k in E[b])
                assert suppliers(3,4)==suppliers(1,4)|suppliers(2,4)
                for g in (1,2):
                    q = {st.index((g,3))}
                    assert suppliers(g,4)==carrying(3,g)==carrying(g,g)==q
                    assert not carrying(g|4,g)
            else:
                raise AssertionError((n,mask,j))


def finish(item):
    L,st = item
    tag = dict(zip(V,L))
    E = [t for d,t in st if d==0]
    singles = {d:t for d,t in st if d in V}
    if set(singles)!=set(V):
        return 'missing singleton', next(j for j in V if j not in singles)
    assert len(E)+4==len(st)
    if len(E)==2:
        # On both C rows some compulsory closed cell requires an empty state.
        need = {j:[t for t in V if j!=t and t&singles[j] and not j&tag[t]]
                for j in V}
        for j,k in combinations(V,2):
            if (singles[j]!=15 and singles[k]!=15 and need[j] and need[k]
                    and not any((j|k)&~t==0 for t in E)):
                return 'two empties', (j,k,need[j][0],need[k][0])
        raise AssertionError(item)
    assert len(E)==1 and all(t!=15 for t in singles.values())
    for j,k in combinations(V,2):
        for t in V:
            if not (j|k)&(t|tag[t]):
                return 'one empty',(j,k,t)
    raise AssertionError(item)


def main():
    if not __debug__:raise SystemExit('Enable assertions')
    hist = census()
    bad = set()
    sizes = Counter()
    labelled = Counter()
    for n,(item,count) in enumerate(hist):
        if n in special:
            assert special[n]==signature(item)
        if n<3:
            label,witness = 'seven group vectors',n
        else:
            assert len(item[1]) in (5,6)
            transfer(n,item,bad)
            label,witness = finish(item)
        sizes[label]+=1
        labelled[label]+=count
        print(n,count,signature(item),'|',label,witness)
    assert bad=={(3,8),(9,4),(9,8),(14,1),(15,1),(15,2),(18,1),(18,2)}
    assert sizes=={'seven group vectors':3,'missing singleton':19,
                   'two empties':12,'one empty':4}
    assert labelled=={'seven group vectors':36,'missing singleton':201,
                      'two empties':234,'one empty':45}
    print('full-row exceptional pairs',sorted(bad))
    print('PASS equality case split,',dict(sizes),dict(labelled))


if __name__=='__main__':
    main()

