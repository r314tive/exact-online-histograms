"""Cross-check h,Q and the two-moving-label weights in the proposed square table."""
from pathlib import Path
import json, os, platform, sys
from itertools import combinations_with_replacement, combinations, product
from fractions import Fraction as Q
from hashlib import sha256
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
z=Path(__file__).resolve().parents[1]/'collapse187'
def read(file):
    payload=(z/file).read_bytes()
    print(sha256(payload).hexdigest(),file)
    return json.loads(payload)
data=read('square187.json')['layers']
T,O=data[1:]
C={(l,c,v):tuple(map(Q,a)) for t,l,c,v,*a in read('square187-axes.json')}
J=list(combinations_with_replacement(range(5),5))
def tags(row,c):
    return row['skip'] if c<0 else row['read'][c]
def w(s,b):
    return {int(l):Q(x) for l,x in (T[s]['next_skip']if b<0 else T[s]['next_read'][b]).items()}
def val(l,c,j,p,q):
    a=C.get((l,c,j),(0,)*8)
    return Q(tags(O[l],c).get(str(j),0))+a[p]+a[4+q]
def P(l,v,p,q):
    return min(val(l,c,J.index(tuple(sorted((*v,c)))),p,q) for c in range(5))
def mass(s,b,v,p,q):
    return sum(t*P(l,v,p,q) for l,t in w(s,b).items())
I={1,2,3,4}
K=(None,44,33,26,20)
def V(i,j):return (0,0,*sorted(I-{i,j}))
W=[(33,2),(46,0),(44,0),(45,-1),(45,0)]
assert [[w(s,b).get(l,0)for l in (127,186)]for s,b in W]==[[Q(2,41)]*2,[Q(2,9),Q(2,15)],[Q(4,123),0],[Q(1,12),Q(7,276)],[0,Q(2,23)]]
assert (Q(2,9)-Q(2,15))*56*Q(45,112)==2
for p,q in product(range(4),repeat=2):
    x=[15,15,7,23][p]
    expected=[[14,x,30-x],[14,15,15],[11,11,14],[11,11,14]]
    hu=['011 011 042 042','011 011 402 402','200 200 510 150','200 200 150 510'][p].split()
    for i in sorted(I):
        assert [276*mass(K[i]+1,-1,V(i,j),p,q) for j in sorted(I-{i})]==expected[i-1]
        assert [138*mass(K[i]+1,i,V(i,j),p,q) for j in sorted(I-{i})]==list(map(int,hu[i-1]))
    for l,a in ((127,[1,1,0,2]),(186,[1,1,2,0])):
        assert 2*P(l,V(1,3),p,q)==a[p] and 2*P(l,V(1,4),p,q)==2-a[p]
for i in I:
    D=170+5*(i-1)
    assert Q(123,2)*w(K[i],0)[D]==(3 if i<=2 else 5)
    assert all(69*w(K[i]+1,j)[D]==(3 if i<=2 else 5) for j in I-{i})
print('PASS h and Q at all sixteen pairs, R and N masses, 127 and 186 weights in five branches, auxiliary correction two')
