"""Small independent check for section 7, build 03. Run with python3 -IBS.

Use the generator only as a supplier of JSON for four selected candidates.
The comparison tables are read from exact/data. No import of any verifier.
Also test a separate one-extra-label exchange on two generated candidates.
Stdlib only. No output files. This is not a replay of all 142 machines.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, lcm, prod
from pathlib import Path
import json
import platform
import runpy

if not __debug__:
    raise SystemExit("Assertions required")

base = Path(__file__).resolve().parents[1] / 'exact'
abc = '01234'
digits = range(5)
sort = lambda w: ''.join(sorted(w))
starts = Counter(sort(w) for w in product(abc, repeat=5))
outputs = sorted(starts)
assert len(outputs) == 126 and sum(starts.values()) == 3125
u = abc
q = Q(1,63)
digests = {
    'single181':'a03fe192ba1ba7ef5681fb9eb3ebdc31b5faf66bff76b97b1095252a39d1cd22',
    'weighted181':'ffe55463e6fec285785ea31067a76016b8689acf376f017a27080cf84d989b3b',
    'machine179':'954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0',
    'reference281':'5814113745e46be5a5f65c04a104a2d2b05b5170a689d93412fd3b19bb889d22',
}
summary = {
    'single181': ((126,181,171),5,2*q,Q(12,21875),1500),
    'weighted181': ((126,181,171),5,2*q,Q(236,459375),1500),
    'machine179': ((126,179,176),0,Q(17,252),Q(54,15625),82200),
    'reference281': ((126,281,206),5,2*q,Q(32,65625),0),
}

def types(pool):
    """Distinguish a singleton from an unused symbol, or match it."""
    if not pool:
        yield (), ()
        return
    a, rest = pool[0], pool[1:]
    for singles, pairs in types(rest):
        yield (a,) + singles, pairs
        yield singles, pairs
    for b in rest:
        for singles, pairs in types(rest.replace(b,'')):
            yield singles, (a+b,) + pairs

def check_shapes():
    # Abstract objects only. Each is recoverable from the five A,B row pairs.
    seen, distribution = set(), Counter()
    for single, pairs in types(abc):
        rowpairs = tuple((
            tuple(2*int(b==j) + int(b!=j and sort(j+b) in pairs) for b in abc),
            tuple((1+int(j in single))*int(b==j) for b in abc)) for j in abc)
        assert rowpairs not in seen
        seen.add(rowpairs)
        rank = rational_rank([tuple(x-y for x,y in zip(a,b)) for a,b in rowpairs])
        assert rank == 5 - len(single) - len(pairs)
        distribution[rank,len(pairs)] += 1
    assert len(seen) == 142
    assert [sum(distribution[r,t] for r in range(6)) for t in range(3)] == [32,80,30]
    assert [sum(distribution[r,t] for t in range(3)) for r in range(6)] == [1,15,55,55,15,1]
    print('Abstract profiles:',len(seen),'distinct, counts by (rank,pairs)',sorted(distribution.items()))

def rational_rank(rows):
    # At most five columns. Elementary row operations over Q.
    A = [list(map(Q,row)) for row in set(rows) if any(row)]
    dim = 0
    for i in digits:
        pivot = next((v for v in A if v[i]),None)
        if pivot is None:
            continue
        dim += 1
        A.remove(pivot)
        A = [[y - v[i]/pivot[i]*x for x,y in zip(pivot,v)] for v in A]
    return dim

@cache
def target(past):
    """Return one dict encoding *all* joint stop columns in formula (1)."""
    z = [past.count(c) for c in abc]
    F = prod(z)//max(z)
    def subwords(i,n,y,mult):
        if i==5:
            if n==0:
                yield y,mult
            return
        for take in range(min(n,z[i])+1):
            yield from subwords(i+1,n-take,y+abc[i]*take,mult*comb(z[i],take))
    result = {('s',y):m for y,m in subwords(0,5,'',1)}
    if F:
        result['s',u] += F
    for v,m in subwords(0,4,'',1):
        for c in abc:
            y = sort(v+c)
            count = m - F*int(y==u)
            if count:
                result[c,y] = count
    den = comb(len(past)+1,5)
    return result, den, Q(comb(len(past),4)-5*F,den)

def parse_layer(layer, next_count):
    # One common integer scale per layer, no rounding.
    D = 1
    for row in layer:
        for values in row.values():
            for dist in [values] if isinstance(values,dict) else values:
                for raw in dist.values():
                    D = lcm(D,Q(raw).denominator)
    def read(raw, bound):
        result = {}
        for j,s in raw.items():
            n = D*Q(s)
            assert type(s) is str and n > 0 and n.denominator == 1
            assert str(int(j))==j and 0<=int(j)<bound
            result[int(j)] = n.numerator
        return result
    parsed = []
    for row in layer:
        assert set(row)==({'skip','read'} | ({'next_skip','next_read'} if next_count else set()))
        skip = read(row['skip'],126)
        stop = {('s',outputs[j]):m for j,m in skip.items()}
        assert len(row['read'])==5
        contributions = defaultdict(lambda: [0]*5)
        for i,c in enumerate(abc):
            rd = read(row['read'][i],126)
            assert sum(rd.values()) + sum(skip.values()) == D
            for j,m in rd.items():
                y = outputs[j]
                assert c in y
                stop[c,y] = m
                contributions[y.replace(c,'',1)][i] += m
        prepared = sum(min(v) for v in contributions.values())
        transitions = {}
        if next_count:
            shared = read(row['next_skip'],next_count)
            assert sum(shared.values()) == sum(skip.values()) and len(row['next_read'])==5
            for i,c in enumerate(abc):
                edge = shared.copy()
                for j,m in read(row['next_read'][i],next_count).items():
                    edge[j] = edge.get(j,0) + m
                assert sum(edge.values()) == D
                transitions[c] = edge
        parsed.append((stop,prepared,transitions))
    return D,parsed

def columns(rows, source):
    mix = {}
    for i,n in rows.items():
        for dst,w in source(i).items():
            mix[dst] = mix.get(dst,0) + w*n
    return mix

def check_mixtures(middle,name):
    # Paper D: exceptional i=j+1 mod 5 and all other i. Compare the entire
    # distribution over middle states, before any choice on the next letter.
    for j in abc:
        s = abc[(int(j)+1)%5]
        A = middle[u+j]
        B = [middle[sort(u.replace(i,'')+j)+i] for i in abc if i not in (j,s)]
        exc = middle[sort(u.replace(s,'')+j)+s]
        if name == 'single181':
            assert exc == A
        else:
            assert B[0] == B[1] == B[2]
            for i in range(181):
                assert 7*exc.get(i,0) == 3*A.get(i,0) + 4*B[0].get(i,0)

def unique(items):
    assert len(items)==len(dict(items))
    return dict(items)

def inspect(name,data,keep=None,pairs=(),extra=2):
    if name in digests:
        assert sha256(data).hexdigest()==digests[name]
    obj = json.loads(data,object_pairs_hook=unique)
    assert set(obj)=={'k','layers'} and obj['k']==5
    layers = obj['layers']
    sizes = tuple(map(len,layers))
    assert len(sizes)==3 and sizes[0]==126
    state = {h:{i:1} for i,h in enumerate(outputs)}
    denom = 1
    visits = 0
    gaps = {}
    terminal = {}
    for t,layer in enumerate(layers):
        if t==1 and name in ('single181','weighted181'):
            check_mixtures(state,name)
        D,rows = parse_layer(layer,sizes[t+1] if t<2 else None)
        assert len(state)==126*5**t
        assert set().union(*(set(mapping) for mapping in state.values())) == set(range(sizes[t]))
        if t==2 and keep is not None:
            # Compare actual terminal distributions up to arbitrary renaming.
            signatures = [tuple(sorted(row[0].items())) for row in rows]
            assert len(set(signatures))==sizes[2]
            for w,mapping in state.items():
                terminal[w] = {signatures[i]:Q(n,denom) for i,n in mapping.items()}
        denom *= D
        next_state = {}
        for word,mapping in state.items():
            expect,E,best = target(sort(word))
            actual = columns(mapping,lambda i:rows[i][0])
            assert actual.keys()==expect.keys() and all(
                m*E==expect[k]*denom for k,m in actual.items()),(name,word)
            visits += 5
            deficit = best - Q(sum(n*rows[i][1] for i,n in mapping.items()),denom)
            if t==2:
                gaps[word] = deficit
            else:
                assert deficit==0
                for c in abc:
                    following = columns(mapping,lambda i:rows[i][2][c])
                    assert sum(following.values())==denom
                    next_state[word+c] = following
        state = next_state
    assert visits==19530 and len(gaps)==3150
    histogram = Counter()
    above = 0
    rows = defaultdict(set)
    for w in (h+c for h in starts for c in abc):
        rows[sort(w)].add(tuple(gaps[w+b] for b in abc))
    assert len(rows)==210
    rank = rational_rank([tuple(x-y for x,y in zip(A,B))
                          for group in rows.values() for A in group for B in group])
    for word,loss in gaps.items():
        h,a,b = word[:5],word[5],word[6]
        count = starts[h]*5
        low = 0
        if h == u and a==b:
            low = 2*q
        if a!=b and h==sort(u.replace(a,'')+b):
            low = q
        assert loss>=low
        if name in ('single181','weighted181'):
            special = low==q and a == abc[(int(b)+1)%5]
            assert loss==((2*q if name=='single181' else Q(10,441)) if special else low)
        if keep is not None:
            if low==q and b not in keep:
                low_target = 2*q
            elif h==u and sort(a+b) in pairs:
                low_target = q
            else:
                low_target = low
            assert loss==low_target
        above += count*(loss>low)
        histogram[loss] += count
    assert sum(histogram.values())==5**8
    mean = sum(x*y for x,y in histogram.items())/5**8
    result = (sizes,rank,max(histogram),mean,above)
    if name in summary:
        assert summary[name]==result
    else:
        k,t = len(keep),len(pairs)
        r = k-t
        assert result==((126,181+k,171+extra*t),r,2*q,Q(240-16*r,328125),1200*(5-k+t))
        assert histogram==Counter({Q(0):381625-1200*t,q:1200*(k+t),2*q:9000-1200*k})
    print('PASS',name,sizes,'rank',rank,'max',max(histogram),'mean',mean,'above',above,
          'stops',visits,'sha256',sha256(data).hexdigest())

    return terminal

def make_row(choose):
    """JSON with no skip; choose(c) lists missing digits g of old parts U_g."""
    measures = []
    for c in abc:
        G = choose(c)
        measures.append({str(outputs.index(sort(u.replace(g,'')+c))):str(Q(1,len(G))) for g in G})
    return dict(skip={},read=measures)

def one_extra_label(raw,pairs):
    """Separate strengthening, directly transform the *unpaired* endpoint JSON.

    For edge E with complement T, let Z_E be uniform on U_g, g!=c, if c in E
    and choose U_c otherwise. With normalized flexible G_g from the generator,
    sum_T P_g + 4/5 sum_T G_g = Z_E + 11/5 sum_E G_g. Transfer 1/126 copies
    of this identity from the preterminal F_j read branch for both orientations.
    The preceding probability of F_j is 2/3, hence 2/3 * 3/126 = 1/63.
    No common skip changes and each pair needs only one new last row.
    """
    doc = json.loads(raw,object_pairs_hook=unique)
    first,mid,last = doc['layers']
    P = {g:str(last.index(make_row(lambda c:g))) for g in abc}
    G = {g:str(last.index(make_row(lambda c:abc.replace(c,'').replace(g,'')))) for g in abc}
    for edge in pairs:
        Z = str(len(last))
        last.append(make_row(lambda c:abc.replace(c,'') if c in edge else c))
        for a,b in (edge,edge[::-1]):
            chosen = first[outputs.index(u)]['next_read'][int(a)]
            assert list(chosen.values()) == ['2/3']
            F = int(next(iter(chosen)))
            rd = mid[F]['next_read'][int(b)]
            def add(i,v):
                new = Q(rd.get(i,'0'))+v
                assert new>0
                rd[i]=str(new)
            for g in abc:
                if g in edge:
                    add(G[g],Q(11,630))
                else:
                    add(G[g],-Q(2,315))
                    add(P[g],-Q(1,126))
            add(Z,Q(1,126))
    return (json.dumps(doc,sort_keys=True,separators=(',',':'))+chr(10)).encode('ascii')

def compare_distributions(base0,base31,terminal,keep,pairs):
    # The unpaired mask can select either endpoint at each full type j.
    # All other types have a terminal law independent of the bit mask.
    touched = set()
    for w in terminal:
        h,a,b = w[:5],w[-2],w[-1]
        z = sort(h+a)
        if set(z)!=set(abc):
            assert base0[w]==base31[w]==terminal[w]
            continue
        j = next(c for c in abc if z.count(c)==2)
        if h==u:
            assert base0[w]==base31[w]
        else:
            assert base0[w]==base0[u+j+b]
        reference = base31 if j in keep else base0
        if terminal[w]!=reference[w]:
            touched.add(w)
    assert touched == {u+d for p in pairs for d in (p,p[::-1])}
    # All terminals in the baseline are already reached without any B_j.
    letters = {i for w,v in base0.items() if w[:5]==u or len(set(w[:6]))<5 for i in v}
    assert len(letters)==171

def main():
    print(platform.system(),platform.machine(),platform.python_version())
    check_shapes()
    for name in digests:
        inspect(name,(base/'data'/(name+'.json')).read_bytes())
    source = base/'all_five.py'
    assert sha256(source.read_bytes()).hexdigest()=='96b676fc8be012817b1cbed9ee39b800c3106174a2032fe21aeddf60a8a3b95c'
    encode = runpy.run_path(str(source))['encode']
    for keep,pairs in [('',()),(abc,()),('124',('14',)),(abc,('04','12'))]:
        mask = sum(1<<int(i) for i in keep)
        term = inspect('mask-'+str(mask)+'-'+','.join(pairs),encode(mask,pairs),keep,pairs)
        if not pairs and mask==0:
            baseline0 = term
        if not pairs and mask==31:
            baseline31 = term
        if pairs:
            compare_distributions(baseline0,baseline31,term,keep,pairs)
            alt = one_extra_label(encode(mask),pairs)
            term = inspect('alt-'+str(mask)+'-'+','.join(pairs),alt,keep,pairs,extra=1)
            compare_distributions(baseline0,baseline31,term,keep,pairs)
    print('PASS terminal law interpolation and support of the pair changes')

if __name__=='__main__':
    main()
