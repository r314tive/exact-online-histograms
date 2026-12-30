"""Incidences only. Necessary conditions in 3/130 proof; no sampling of real weights."""
from itertools import combinations as choose, combinations_with_replacement as bags, permutations as perms
from collections import Counter
import os,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
I=(0,1,2,3)
T=I[1:]
def ed(i,j):return (1<<i)|(1<<j)
edges=[ed(*e)for e in choose(I,2)]
def star(i):return {e for e in edges if e & (1<<i)}
def subsets(s):
    for n in range(len(s)+1):
        for v in choose(s,n):yield set(v)
def centre_sizes(n,k=4):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for v in centre_sizes(n-i,k-1):yield (i,*v)
def cases(z):
    # A missing non-root centre forces its three incident axes by R.
    for a in range(7-z):
        for axes in choose(edges,a):
            A=set(axes)
            for total in range(7-z-a):
                for L in centre_sizes(total):
                    if any(L[j]==0 and star(j)-A for j in T):continue
                    for y in range(1+min(L[0],1)):
                        yield A,L,y
possible_users=[tuple(c)for k in (1,2)for c in choose(I,k)]
def rule(A,L,y,users,miss):
    # If chi vanishes then every arrow to 0 must be absent.
    if not y and any((j,0)not in miss for j in T):return 'chi'
    for i in I:
        out=[j for j in I if j!=i and (i,j)not in miss]
        if not out:return 'no positive g'
        rows=[]
        for j in I:
            if i==j:continue
            forbidden=(i,j)in miss and (y if not j else ed(i,j)not in A)
            full=L[j]>1 or (L[j]==1 and not forbidden)
            rows.append(star(j) if full else star(j)&A)
        if sum(1 for s in rows if s)<2:return 'rank'
        if len(out)==1 and (15^ed(i,out[0]))not in set.union(*rows):return 'opposite'
    for i,j in perms(I,2):
        if L[j]!=1 or ed(i,j)in A:continue
        for t in I:
            if t==i or t==j or users[t]:continue
            if L[i]==1 and ed(i,t)not in A and ed(t,j)not in A and (i,j)not in miss and (j,i)not in miss:
                return 'triangle'
        if not j or ed(j,0)in A:continue
        if not i and y and L[0]==1 and (j,0)not in miss and any(t!=j and not users[t] and ed(j,t)not in A for t in T):
            return 'root line'
        if i and len(users[i])==1 and users[i]<=users[j]:
            if (i,0)in miss and (L[0]==0 or (L[0]==1 and y)):return 'shared, zero r'
            if (j,0)not in miss and L[0]==1 and y:return 'shared, line r'
    return 'survives'
for z in range(7):
    n=0
    count=Counter()
    for A,L,y in cases(z):
        n+=1
        for family in bags(possible_users,z):
            users=[{h for h,u in enumerate(family)if i in u}for i in I]
            # Every omitted arrow needs a wide supplier taking i but not j.
            optional=[(i,j)for i,j in perms(I,2) if users[i]-users[j]]
            for miss in subsets(optional):
                key=rule(A,L,y,users,miss)
                count[key]+=1
                assert key!='survives',(A,L,y,family,miss)
    print(z,'shapes',n,'before chi',sum(count.values()),'after chi',sum(count.values())-count['chi'],sorted(count.items()))
print('PASS all dimensions and wide incidences below D+z=7')
