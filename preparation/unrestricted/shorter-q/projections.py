"""Both finite projections. Test only signs and labelled incidences.
No weak target, numerical deficit, choice of maxima, or two-edge marking.
Pre-compression Z uses two star rows at non-root centres. See endpoint.tex.
Adapted from the independent review-quarter/incidence.py.
"""
from collections import Counter
from itertools import product, permutations, combinations, combinations_with_replacement
from hashlib import sha256
from pathlib import Path
import platform,os,sys
assert __debug__
V=frozenset(range(4))
R,T,J,K=range(4)
E=tuple(combinations(range(4),2))
U=[frozenset(c) for n in range(3) for c in combinations(range(4),n)]
def edge(i,k):return (i,k)if i<k else(k,i)
def names(x):return ''.join(map(str,sorted(x))) or '-'
def grade(A,h,W,second,use_z):
    lines={i for i in V if h[i]==1}
    missing={i for i in V if h[i]==0}
    users=[{w for w,q in enumerate(W)if a in q}for a in range(4)]
    nbr=[{b for b in V-{a} if edge(a,b) not in A}for a in range(4)]
    free={a for a in V if not users[a]}
    mandatory={(a,b) for a,b in permutations(V,2) if users[a]<=users[b]}
    triplets=[v for v in permutations(V,3) if all(edge(*e) not in A for e in combinations(v,2))]
    if second:
        # Rule R already required in the outer loop. A shared sole wide cannot
        # fill the skip of an absent root on a triangle through a non-root line.
        if not h[R] and any(k==R and i in lines and len(users[s])==1 and users[s]<=users[i] for s,i,k in triplets):return
    elif use_z:
        absent={s for s in missing-{R} if nbr[s]}
        if any(len(nbr[s])>=2 for s in absent):return
        if any(edge(a,b) in A for a,b in combinations(absent,2)):return
    blocked={(a,b)for a,b in permutations(V,2) if b in missing and (b in nbr[a] or b==R and not second)}
    for a,b in permutations(lines,2):
        if b in nbr[a] and nbr[a]&nbr[b]&free and (b,a)in mandatory:blocked.add((a,b))
    if blocked&mandatory:return
    opts=[[frozenset(c)for n in range(h[b]+1)for c in combinations(sorted(V-{b}),n)]for b in range(4)]
    for marks in product(*opts):
        arrows=set(mandatory)
        positive=set()
        tested={}
        for s in range(4):
            disabled={i for i in V-{s} if len(marks[i]-{s})==h[i]}
            targets={i for i in V-{s} if (s,i)not in blocked and (i not in disabled or (i not in nbr[s] and (i!=R or second)))}
            if not targets or any((s,i)in mandatory and i not in targets for i in V-{s}):break
            valid={i for i in V-{s} if s not in marks[i] and (not second or (s,i)!=(T,R) or {J,K}<=nbr[R])}
            tested[s]=[e for e in combinations(sorted(valid),2) if e not in A]
            n=len(tested[s])
            if n and len(targets)<2:break
            if n and len(targets)==2:
                arrows.update((s,i)for i in targets)
                if n==3:positive.update(targets&lines&nbr[s]&valid)
        else:
            for s,i,k in triplets:
                if (i,k)in arrows and (k,i)in arrows:
                    if s in free and i in lines and k in lines:break
                    if i in positive and k in positive and edge(i,k)in tested[s] and not (users[s]-users[i]-users[k]):break
                if {s,i,k}<=positive and len(users[i])==1 and users[i]==users[k]:break
            else:
                yield marks
def exhaust(second,use_z=True):
    tally=[]
    phase='compressed'if second else 'original'if use_z else 'without-Z'
    for z in range(5):
        number=0
        buckets=Counter()
        for h in product(range(5-z),repeat=4):
            for m in range(7-z-sum(h)):
                if sum(h)+m<max(h)+2:continue
                for A in combinations(E,m):
                    if second and any(not h[s] and any(edge(s,b) not in A for b in V-{s})for s in (T,J,K)):continue
                    for W in combinations_with_replacement(U,z):
                        number+=1
                        for marks in grade(A,h,W,second,use_z):
                            key='other'
                            if not W and m==6 and not sum(h):key='six'
                            if not W and h==(1,1,1,1) and m==2 and len(set(A[0]+A[1]))==4:key='square'
                            if z==2 and h==(1,1,1,1) and W[0]|W[1]==V and not A:key='double'
                            if z==1 and h==(0,1,1,1) and m==2 and len(set(A[0]+A[1]))==4 and tuple(sorted(W[0]))in A and R not in W[0]:key='absent-root'
                            if use_z:
                                assert not any(marks) and key!='other'
                                print(phase,z,key,'axes','.'.join(map(names,A)),'ranks',''.join(map(str,h)),'wide','.'.join(map(names,W)),'marks','.'.join(map(names,marks)))
                            buckets[key]+=1
        print(phase,z,'candidates',number,'result',dict(buckets))
        tally.append((number,dict(buckets)))
    if not use_z:
        assert not second
        assert [sum(s.values())for n,s in tally]==[3,144,78,0,0]
    if use_z:
        expect=[{'six':1,'square':3},{'absent-root':3},{'double':3},{},{}] if second else [{'square':3},{},{'double':3},{},{}]
        counts=[245,693,726,286,0] if second else [2767,14157,32670,38610,15015]
        assert tally==list(zip(counts,expect))
    print('tally',phase,[sum(b.values())for n,b in tally],flush=True)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    print('sha256',sha256(Path(__file__).read_bytes()).hexdigest(),Path(__file__).name)
    exhaust(False)
    exhaust(True)
    exhaust(False,False)
    print('PASS both projections and test without auxiliary rows')
