"""Small independent checks. No global branch elimination or prior scripts.
Run with: python3 -IBS check.py
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as cwr, permutations, product
from pathlib import Path
import json, os, platform, sys
if not __debug__:raise SystemExit('enable assertions')
root=Path(__file__).resolve().parents[1]
print('Native',sys.platform,platform.mac_ver()[0],platform.machine(),sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))

def subsets(u):
    for k in range(len(u)+1):
        for v in choose(u,k):
            yield frozenset(v)
def word(*a):return ''.join(sorted(''.join(a)))
def words(n):return [''.join(t)for t in cwr(A,n)]
def minors(s,n):return Counter(''.join(t)for t in choose(s,n))
def add(a,b,m):
    r=a.copy()
    for k,t in b.items():
        w=r.get(k,0)+t*m
        if w:r[k]=w
        else:r.pop(k,None)
    return r
def rank(rows):
    basis={}
    for row in rows:
        a=dict(row)
        while a:
            j=min(a)
            if j not in basis:
                basis[j]={key:Q(t,a[j])for key,t in a.items()}
                break
            a=add(a,basis[j],-a[j])
    return len(basis)
A='01234'
I=A[1:]
Y=words(5)
U={i:A.replace(i,'') for i in A}
edges=set('00'+a+b for a,b in choose(I,2))
blocks=set(v for v in words(4) if len(set(v))==3)-edges
q={word('0',U[i]) for i in I}
bad={word('00',i,i,j) for i,j in permutations(I,2)}
sift={z: (minors(z,5),minors(z,4)) for z in words(7) if len(set(z))<5}
assert len(sift)==315
for z,(S,P) in list(sift.items()):
    if any(word(i,U[j]) in S and word(i,i,k,k,l) in S for i,j,k,l in permutations(I)):
        del sift[z]
assert len(sift)==275
for z,(S,P) in list(sift.items()):
    touched=edges&P.keys()
    if len(touched)>1 and blocks&P.keys():
        del sift[z]
        continue
    for v in edges:
        assert sum(S[word(v,c)]*(v.count(c)+1)for c in A)==3*P[v]
    # The test below concerns distinct physical edge COORDINATES, not the
    # number of tags at an edge, nor the support after cancellation.
    if len(touched)>1:
        assert not bad&S.keys() and not blocks&P.keys()
        assert any(all(j not in v for v in touched)for j in I)
    else:
        assert not q&S.keys()
assert len(sift)==251 and rank(S for S,P in sift.values())==125
print('PASS 315 -> 275 -> 251, skip rank 125 over Q, contacts and aggregate cancellations')

# Negative control for the possible misreading of "two contacts".
f=root/'refute180/step186/one186.json'
blob=f.read_bytes()
digest=sha256(blob).hexdigest()
print('SHA256',digest, f.name)
assert digest=='e93881c99dbe4054641aba09d90e3a199b53bd35d1567f0912b26860ef637e08'
L,T,R=json.loads(blob)['layers']
def pure(row):
    d={('S',Y[int(k)]):Q(m)for k,m in row['skip'].items()}
    rd=[{('P',Y[int(k)].replace(c,'',1)):Q(m)for k,m in rr.items()}for c,rr in zip(A,row['read'],strict=True)]
    assert rd.count(rd[0])==5 and sum(rd[0].values())+sum(d.values())==1
    return d|rd[0]
r1,r2=map(pure,(R[16],R[126]))
mix={k:m/2 for k,m in add(r1,r2,1).items()}
assert mix=={('S','00112'):Q(3,8),('P','0011'):Q(1,8),('P','0012'):Q(1,2)}
contacts={v:{(t,w) for t,w in mix if (t=='P' and w==v)or (t=='S' and v in minors(w,4))} for v in edges}
assert {v:len(c) for v,c in contacts.items() if c}=={'0012':2}
assert 3*mix['P','0012']-2*mix['S','00112']==Q(3,4)
def weights(row,b):
    return {int(i):Q(m)for i,m in (row['next_skip']if b=='*'else row['next_read'][int(b)]).items()}
delta={}
for i,b in [(5,'2'),(6,'1'),(16,'*')]:
    a=weights(T[i],b)
    t=Q(1,100)
    assert a[16]>t and a[126]>t
    assert add(add({},r1,a[16]),r2,a[126])==add(add(add({},r1,a[16]-t),r2,a[126]-t),mix,2*t)
    delta[i,b]=2*t
target='0000112'
S,P=sift[target]
assert edges&P.keys()=={'0012'} and S['00112']>0
examples=[]
for w,row in zip(Y,L,strict=True):
    for a,b in product(A,repeat=2):
        if word(w,a,b)!=target:continue
        mu=add(weights(row,'*'),weights(row,a),1)
        coeff=sum(56*m*delta.get((s,u),0)for s,m in mu.items()for u in ('*',b))
        assert coeff>0
        examples.append((w,a,b,coeff))
assert len(examples)==8
print('PASS negative control. Mixed label',mix,'preserves all rows using one additional label')
print('On 0000112, counting two tags instead of distinct edges would retain a false kappa in every representative',examples)

# Independent discrete case partition. Use actual nonnegative integer lambda
# values per vertex and a separate surplus D-D0. No grid of real probabilities.
V=frozenset(I)
def pairs(S):return {word(i,j)for i,j in choose(S,2)}
E=pairs(V)
tally=Counter()
patterns=Counter()
for dims in product(range(3,7),repeat=4):
    marks=sum(d<=4 for d in dims)
    m0=130+sum(5 if d==3 else d for d in dims)
    assert m0+marks+6+23==179+dims.count(3)+dims.count(6)
    patterns[dims.count(3)]+=1
print('PASS budget check',sum(patterns.values()),'ordered dimension assignments')
def triangle(arcs,good,source):
    return any(i in source and j in good and l in good and {(i,j),(i,l),(j,l),(l,j)}<=arcs for i,j,l in permutations(I,3))
for K in subsets(I):
    b=4-len(K)
    for D in range(6-b):
        for z in range(6-b-D):
            if not K:
                assert D+z<=1
                tally['empty']+=1
                continue
            if D<2:continue
            if D==2:
                if z<=1 or (b==0 and z==2):continue
                if b:
                    assert z==2 and len(pairs(K))>D
                    tally['missing active pair']+=1
                else:
                    assert z==3
                    for axes in choose(E,2):
                        if set(''.join(axes))==set(I):
                            assert len(set(axes[0]+axes[1]))==4
                            tally['matching D=2']+=1
                continue
            assert z<=1 or (z==2 and b==0)
            for axes in subsets(E):
                if len(axes)>D:continue
                for vector in product(*(range(1+sum(i in e for e in E-axes))for i in I)):
                    lam=dict(zip(I,vector))
                    extra=D-sum(vector)-len(axes)
                    if extra<0:continue
                    active={i for i in I if lam[i]}
                    missing=V-active
                    if not pairs(missing)<=axes:continue
                    base={(i,j)for i,j in permutations(I,2)if i in K and word(i,j)not in axes}
                    if z==0 and any(j in missing for i,j in base):continue
                    r=len(active)
                    assert r
                    if r==4:
                        if z:
                            assert not axes and z==1 and K==V and not extra and set(vector)=={1}
                            tests=[(qset,used)for qset in subsets(V)for used in subsets(V-qset)if used!=V]
                        else:tests=[(set(),set())]
                        for qset,used in tests:
                            arcs={(i,j)for i,j in base if i not in used or j not in qset}
                            candidates={j for j in I if lam[j]==1 and sum(y==j for x,y in arcs)>=2}
                            for unclean in subsets(candidates):
                                if len(unclean)>extra:continue
                                assert triangle(arcs,candidates-unclean,K-used)
                                tally['triangle']+=1
                    elif r==3:
                        assert z>0
                        valid=[(i,j)for i,j in choose(K&active,2)if lam[i]==lam[j]==1 and not pairs({i,j}|missing)&axes]
                        assert valid and(z!=2 or len(valid)==3)
                        tally['missing centre pin']+=1
                    elif r==2:
                        if not z:
                            assert K==missing and axes==pairs(K)and D==3 and b==2 and not extra
                            tally['two inactive']+=1
                        elif pairs(active)<=axes:
                            assert axes==pairs(active)|pairs(missing) and z==1 and D==4 and not b and not extra
                            tally['matching D=4']+=1
                        else:
                            assert any(a in K and lam[c]==1 and all(word(a,j)not in axes for j in missing)and any(word(c,j)not in axes for j in missing)for a,c in permutations(active))
                            tally['two centres, row G']+=1
                    else:
                        assert axes==pairs(missing) and D==4 and not extra
                        if K&active:
                            assert z==1 and b==0
                            tally['sole active centre, g=0']+=1
                        else:
                            assert z==0 and b==1 and K==missing
                            tally['one inactive']+=1
print('PASS finite case partition including directional and unclean-line choices',sorted(tally.items()))

# For any matched pair, all four ordered demands require different second
# indices. The four unspecialized correction coordinates in each order use
# only crossing words. A complement edge changes neither crossing status.
for i,l,j,k in permutations(I):
    crossing={word('00',a,c) for a in (i,l)for c in (j,k)}
    for t,v in ((j,k),(k,j)):
        for w in [word('00',l,t),word('00',i,t)]:
            assert w in crossing and word('00',*(V-set(w))) in crossing
        assert minors(word('00',l,l,t),4)[word('00',l,t)]==2
        assert minors(word('0',U[i]),4)[word('00',l,t)]==1
    assert 148+13+19+4+4==188
print('PASS 24 ordered partner choices, complementary crossings and gap multiplicities')
