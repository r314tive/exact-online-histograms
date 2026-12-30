"""Finite check for extending the lower bound in endpoint.tex to e<5/8.
Only the analytical hypotheses specified in REVIEW.ru.md are used.
Root 0. In the first projection vertex 1 is the exceptional index if present.
In the second projection vertex 1 is the fixed position t.
"""
from itertools import combinations as sets,combinations_with_replacement as bags,product
from collections import Counter
import os,platform,sys
assert __debug__
V=frozenset(range(4)); E=frozenset(map(frozenset,sets(V,2)))
def sub(items,size):
    for k in range(min(len(items),size)+1):
        yield from map(frozenset,sets(items,k))

def trial(N,h,F,arrows,users,K,faces,compressed,heavy,base):
    ok={}
    clear=h[0]==0 or h[0]==1 and (1,0) in arrows
    pos=set()
    known=set(arrows)
    for j in V:
        S=set(V-{j})
        for i in V-{j}:
            if ((not compressed and i==0) or i in N[j]) and len(K[i]-{j})==h[i]:
                S.discard(i)
                # If i cannot contribute to L_j, choose a line k satisfying R.
                # A sole wide at j shared with k forces L_j[ik]=0, L_j[jk]=1.
                extra = heavy or (compressed and (not base or i==0 and h[0]==0))
                if extra and i in N[j] and len(users[j])==1:
                    for k in (N[i]&N[j]) - ({0} if compressed else {0,1}):
                        if h[k]==1 and users[j]<=users[k]:
                            return False
            if h[i]==h[j]==1 and i in N[j] and (i,j) in arrows and F&N[j]&N[i]:
                S.discard(i)
        if not S or any((j,i) in arrows for i in V-{j}-S):
            return False
        tested=[{i,k} for i,k in sets(V-{j},2) if i in N[k] and j not in K[k] and j not in K[i]]
        if compressed:
            if j==1 and not {2,3}<=N[0]:
                tested=[e for e in tested if 0 not in e]
            ok[j]=tested
        else:
            # At the exceptional edge, positivity is used only if the
            # root loss vanishes (root absent or pinned by a mandatory arrow).
            ok[j]=[e for e in tested if not heavy or e!={0,1} or clear]
        if ok[j] and len(S)==1:
            return False
        if ok[j] and len(S)==2:
            known.update((j,i) for i in S)
            if len(tested)==3:
                for i in S:
                    if i not in N[j] or h[i]!=1:continue
                    if compressed:
                        if i==0 and j==1 and not base:continue
                    elif heavy and i==1 and j not in {0,1} and h[0]>0:continue
                    pos.add(i)
    for face in faces:
        for j in face:
            i,k=face-{j}
            if face<=pos and users[i]==users[k] and len(users[i])==1:
                return False
            if (i,k) in known and (k,i) in known:
                if h[i]==h[k]==1 and j in F:
                    return False
                if {i,k}<=pos and {i,k} in ok[j] and users[j]<=users[i]|users[k]:
                    return False
    return True

def shapes(z,compressed,heavy,base):
    count=0
    survivors=[]
    options=[]
    for W in bags(list(sub(V,2)),z):
        users={i:{a for a,t in enumerate(W) if i in t} for i in V}
        F={i for i in V if not users[i]}
        arrows={(j,i) for j in V for i in V-{j} if users[j]<=users[i]}
        options.append((W,F,arrows,users))
    for A in sub(E,6-z):
        N={i:{j for j in V-{i} if {i,j} not in A} for i in V}
        faces=[t for t in map(frozenset,sets(V,3)) if all(t-{i}<=N[i] for i in t)]
        room=6-z-len(A)
        for h in product(range(room+1),repeat=4):
            if sum(h)>room or len(A)+sum(h)<2+max(h):
                continue
            dangling={i for i in V-{0} if h[i]==0 and N[i]}
            if compressed and dangling:continue
            count+=len(options)
            if any(len(N[i])>1 for i in dangling) or any(k not in N[i] for i,k in sets(dangling,2)):
                continue
            if heavy and dangling-{1}:continue
            for W,F,arrows,users in options:
                if any(h[i]==0 and ((not compressed and i==0) or i in N[j]) for j,i in arrows):
                    continue
                for K in product(*(sub(V-{i},h[i]) for i in V)):
                    if trial(N,h,F,arrows,users,K,faces,compressed,heavy,base):
                        survivors.append((A,h,W,K))
    assert count==((245,693,726,286,0) if compressed else (2767,14157,32670,38610,15015))[z]
    print('z',z,'patterns',count,'survivors',len(survivors),flush=True)
    for x in survivors:print(x)
    return survivors

def classify(shape):
    A,h,W,K=shape
    assert not any(K)
    if not W and h==(0,0,0,0) and A==E:return 'axes'
    if W and not A and h==(1,1,1,1) and len(W)==2 and W[0]|W[1]==V:return 'two'
    assert len(A)==2 and frozenset.union(*A)==V
    if not W and h==(1,1,1,1):return 'square'
    assert len(W)==1 and h==(0,1,1,1) and W[0] in A and 0 not in W[0]
    return 'absent'
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
for compressed,heavy,base in [(False,False,True),(False,True,False),(True,False,True),(True,False,False)]:
    print('compressed',compressed,'exceptional',heavy,'original rule for projection 2',base)
    left=[x for z in range(5) for x in shapes(z,compressed,heavy,base)]
    stats=Counter(map(classify,left))
    assert stats==({'axes':1,'square':3,'absent':3,'two':3} if compressed else {'square':3,'two':3})
    print('PASS',stats,flush=True)
