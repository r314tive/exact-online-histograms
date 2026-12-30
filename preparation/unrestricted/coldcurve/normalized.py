"""Triangular certificate for the seven-letter read probabilities of uniform190.

Independent exact verification. Only the standard library and three input JSONs.
Run python3 -IBS normalized.py > normalized.log
All indices here are zero based. A witness has columns
round, state, first-five histogram number, sixth letter, b, output number.
The comparison seventh letter is 3-b, the final letter is 0.
"""
import json, hashlib, platform, sys, os
from fractions import Fraction
from pathlib import Path
from itertools import combinations_with_replacement as cwr
if not __debug__: raise RuntimeError("Enable assertions")
U = Path(__file__).resolve().parents[1]
def distinct(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
def load(path):
    s=path.read_bytes()
    print('#', hashlib.sha256(s).hexdigest(), path.name)
    return json.loads(s,object_pairs_hook=distinct)
print('#',platform.platform(),platform.machine(),sys.version.split()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
z,m,a=load(U/'search186'/'uniform190.json')['layers']
axes=load(U/'search186'/'uniform190-axes.json')
assert z==load(U.parent/'exact'/'data'/'machine179.json')['layers'][0]
assert list(map(len,(z,m,a)))==[126,179,190]
def positive(row,n):
    assert all(0<=int(x)<n and str(int(x))==x and Fraction(y)>0 for x,y in row.items())
    return frozenset(map(int,row))
def total(row): return sum(map(Fraction,row.values()))
letters=range(5)
Y=list(cwr(letters,5))
def word(i):return ''.join(map(str,Y[i]))
mu={}
for t,row in enumerate(z):
    x=positive(row['next_skip'],179)
    for j in letters:
        v=row['next_read'][j]
        assert total(row['next_skip'])+total(v)==1
        mu[t,j]=x | positive(v,179)
r={}
for s,row in enumerate(m):
    sk=total(row['next_skip'])
    positive(row['next_skip'],190)
    for b in letters:
        v=row['next_read'][b]
        assert total(v)>0 and total(v)+sk==1
        r[s,b]=positive(v,190)
print('# positive seventh reads',len(r),'zero seventh skips',sum(not t['next_skip'] for t in m))
hit=set().union(*(r[s,b] for s in range(179) for b in (1,2)))
assert all(t==1 and (l not in hit or c not in (-1,0)) for t,l,c,y,*x in axes)
print('# labels hit at b=1,2',len(hit),'overlap with skip or c=0 correction coordinates',0)
fin={}
for l in hit:
    t=a[l]
    assert total(t['skip'])+total(t['read'][0])==1
    fin[l]=positive(t['skip'],126) | positive(t['read'][0],126)
O={(s,b):frozenset().union(*(fin[l] for l in r[s,b])) for s in range(179) for b in (1,2)}
# As a stronger sufficient criterion, require both probabilities at other
# remaining states to be zero. No test of cancellation of two positive numbers.
left=set(range(179))
sizes=[]
print('# round state z sixth b y word6 histogram5')
while left:
    wave={}
    for (t,j),states in mu.items():
        subset=states&left
        for s in sorted(subset):
            if s in wave:continue
            forbidden=set().union(*(O[g,b] for g in subset-{s} for b in (1,2)))
            for b in (1,2):
                allowed=O[s,b]-O[s,3-b]-forbidden
                if allowed:
                    wave[s]=(t,j,b,min(allowed))
                    break
    assert wave, sorted(left)
    sizes.append(len(wave))
    for s,(t,j,b,y) in sorted(wave.items()):
        valid=[(g,d) for g in sorted(mu[t,j]&left) for d in (1,2) if y in O[g,d]]
        assert valid==[(s,b)]
        print(len(sizes),s,t,j,b,y,word(t)+str(j),word(y))
    left-=wave.keys()
assert sizes==[133,34,11,1]
print('# PASS all 179 columns in waves',sizes,'using conditional output laws at b=1,2 and c=0 only')
