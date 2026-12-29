"""Rebuild both upper witnesses with integer Walsh transforms.

The script imports no supplement code. A partial transcript contributes an
indicator of a face of the Boolean cube, whose Walsh coefficients are known.
"""
import json
import sys
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb,lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required")
ROOT = Path(__file__).resolve().parents[1] / "upper"
def walsh(a):
    a = list(a)
    m = 1
    while m < len(a):
        for i in range(0,len(a),2*m):
            for h in range(i,i+m):
                a[h],a[h+m] = a[h]+a[h+m],a[h]-a[h+m]
        m *= 2
    return a

def face(target,h,v):
    # Unnormalized transform of v times the indicator of true words matching h.
    assert len(target) == 1<<len(h)
    fixed = sum(1<<i for i,x in enumerate(h) if x != '*')
    b = sum(1<<i for i,x in enumerate(h) if x == 'B')
    v <<= h.count('*')
    s = fixed
    while True:
        target[s] += -v if (s&b).bit_count()%2 else v
        if not s:
            break
        s = (s-1)&fixed

def values(a):
    answer = walsh(a)
    assert all(x%len(a)==0 for x in answer)
    return [x//len(a) for x in answer]

def verify(tag):
    raw = (ROOT/('opt-'+tag+'.json')).read_bytes()
    doc = json.loads(raw)
    count_a,count_b = tuple(map(int,tag))
    assert doc['d']==8 and doc['c']==[count_a,count_b]
    assert len(doc['entries'])=={'20':3668,'11':3132}[tag]
    print(tag,sha256(raw).hexdigest(),len(doc['entries']))
    unit = lcm(*(Q(v).denominator for _,_,v in doc['entries']),
               *(comb(j+2,2)*(j+3) for j in range(9)))
    vectors = [[[0]*(1<<j) for _ in range(3)] for j in range(9)]
    skips = [[0]*(1<<j) for j in range(8)]
    mass = {'':unit}
    pairs = set()
    for h,g,x in doc['entries']:
        assert 1 <= len(h) <= 8 and set(h) <= set('*AB') and '*' in h
        assert g in ('AA','AB','BB') and (h,g) not in pairs
        pairs.add((h,g))
        iv = Q(x)*unit
        assert iv.denominator==1 and iv>0
        iv = int(iv)
        mass[h] = mass.get(h,0)+iv
        face(vectors[len(h)][g.count('B')],h,iv)
        if h[-1]=='*':
            face(skips[len(h)-1],h[:-1],iv)
    delta = []
    for j in range(9):
        v = list(map(values,vectors[j]))
        if j<8:
            skip = values(skips[j])
            delta.append([])
        n = j+2
        den = comb(n,2)
        for w in range(1<<j):
            h = ''.join('B' if w&(1<<i) else 'A' for i in range(j))
            b = count_b+w.bit_count()
            a = n-b
            want = (comb(a,2),a*b,comb(b,2))
            residual = [want[g]*unit//den-v[g][w] for g in range(3)]
            assert min(residual)>=0
            mass[h] = sum(residual)
            if j<8:
                assert 0<=skip[w]<=unit
                base = (2*den-a*b)*unit//(den*(n+1))
                delta[j].append(Q(base-(unit-skip[w]),unit))
    parents=0
    for j in range(8):
        for seq in product('AB*',repeat=j):
            h=''.join(seq)
            assert mass.get(h,0)-mass.get(h+'*',0)==mass.get(h+'A',0)==mass.get(h+'B',0)
            parents+=1
    print("checked",parents,"parents, 511 word laws, 255 read probabilities")
    return [sum(delta[j][w%2**j] for j in range(8)) for w in range(128)]

def L(f):
    # Prefix projection retains subsets of the prefix. The kth difference
    # is twice the restricted transform with precisely bit k present.
    g = walsh(f)
    gain=0
    for k in range(1,8):
        d = max(map(abs,walsh(g[2**(k-1):2**k])))/64
        gain += Q(2*k+5,2)*d
    return gain

print(sys.version)
aa = verify('20')
ab = verify('11')
F,T,U = [],[],[]
for i in range(128):
    x,y,z = aa[i],aa[127-i],(ab[i]+ab[127-i])/2
    F.append((x+y+2*z)/4)
    T.append((x-y)/2)
    U.append((x+y-2*z)/4)
assert sum(T)==0
H = sum(Q(1,j) for j in range(3,11))
G = sum(F)/128
C = L(F)+L(T)/10+Q(7,4)*max(map(abs,T))+Q(15,8)*max(map(abs,U))
upper = Q(1,2)-G/H
for name,value in [('G',G),('H',H),('L(F)',L(F)),('L(T)',L(T)),('||T||',max(map(abs,T))),
                   ('||U||',max(map(abs,U))),('C',C),('H/2-C',H/2-C),('upper',upper)]:
    print(name,value,float(value))
assert G==Q(1300448253921737,224210188238198400)
assert C < Q(593,1000) < H/2
assert upper==Q(158894172350394223,320389241208631920) < Q('0.495942')
print("PASS")
