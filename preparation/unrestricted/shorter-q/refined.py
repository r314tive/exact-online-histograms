"""Labelled incidence tests for the two projections at excess below 5/8.

R is the root, T the distinguished exceptional index, if any, in the
first projection or the fixed position in the second. These are necessary
conditions only. Every surviving pattern is printed and checked.
"""
from itertools import combinations as choose, combinations_with_replacement as bags, product, permutations
from collections import Counter
import os,platform,sys
if not __debug__:raise SystemExit('use python3 -IBS')
R,T,J,K=V=tuple(range(4))
E=tuple(choose(V,2))
def edge(i,k):return (i,k) if i<k else (k,i)
def sub(S,n):return tuple(frozenset(v)for i in range(n+1)for v in choose(S,i))
users=sub(V,2)
def try_marks(VV,h,neighbours,faces,W,marks,compressed,heavy,control):
    marked=[set()for _ in V]
    for i,who in enumerate(W):
        for s in who:marked[s].add(i)
    line={i for i in V if h[i]==1}
    regular=({T,J,K}if compressed else {J,K}if heavy else set())
    mandatory={(s,i)for s,i in permutations(V,2)if marked[s]<=marked[i]}
    free={s for s in V if not marked[s]}
    prohibited={(i,k)for s,i,k in faces if {i,k}<=line and s in free and (k,i)in mandatory}
    if prohibited&mandatory:return
    exhausted=[{i for i in V if i!=s and len(marks[i]-{s})==h[i]}for s in V]
    if control!='no_triangle':
        for s,i,k in faces:
            if k in regular&line and i in exhausted[s] and len(marked[s])==1 and marked[s]<=marked[k]:
                return
    known=set(mandatory)
    positive=set()
    certain=set()
    zero=(not h[R] and control!='no_absent')or(h[R]==1 and (T,R)in mandatory and control!='no_pin')
    for s in V:
        possible={i for i in V if i!=s and (s,i)not in prohibited and
                  (i not in exhausted[s]or (i not in neighbours[s]and (compressed or i!=R)))}
        if any((s,i)in mandatory and i not in possible for i in V):return
        tested={e for e in VV[s] if all(s not in marks[i]for i in e)}
        if compressed and s==T and (control=='no_transfer'or not {J,K}<=neighbours[R]):
            tested={e for e in tested if R not in e}
        strong=tested-{(R,T)} if heavy and not zero else tested
        certain.update((s,e)for e in strong)
        if not possible or (strong and len(possible)<2):return
        if not strong or len(possible)!=2:continue
        known.update((s,i)for i in possible)
        # No positive-line test is needed inside the compressed enumeration.
        if compressed or len(tested)!=3:continue
        for i in possible&line&neighbours[s]:
            if heavy and i==T and (control=='no_positive' or (s!=R and h[R])):continue
            positive.add(i)
    for s,i,k in faces:
        if (i,k)in known and (k,i)in known:
            if control!='no_recheck'and {i,k}<=line and s in free:return
            if {i,k}<=positive and (s,edge(i,k))in certain and marked[s]<=marked[i]|marked[k]:return
        if {s,i,k}<=positive and len(marked[i])==1 and marked[i]==marked[k]:return
    return True
def run(mode,control=None):
    compressed=mode=='combined'
    heavy=mode=='exceptional'
    patterns=[0]*5
    survivors=set()
    for z in range(5):   # at least two coordinates are needed
        ww=list(bags(users,z))
        for na in range(7-z):
            for A in choose(E,na):
                neighbours=[{i for i in V if s!=i and edge(s,i)not in A}for s in V]
                faces=[(s,i,k)for s,i,k in permutations(V,3)
                       if i in neighbours[s]and k in neighbours[s]&neighbours[i]]
                VV=[[e for e in E if s not in e and e not in A]for s in V]
                room=6-z-na
                for h in product(range(room+1),repeat=4):
                    if sum(h)>room or na+sum(h)<2+max(h):continue
                    missing={i for i in (T,J,K)if not h[i]and neighbours[i]}
                    if compressed and missing:continue
                    patterns[z]+=len(ww)
                    if heavy and missing-{T}:continue
                    if control!='no_degree' and any(len(neighbours[i])>1 for i in missing):continue
                    if control!='no_pair' and any(edge(i,k)in A for i,k in choose(missing,2)):continue
                    opts=[sub([s for s in V if i!=s],h[i])for i in V]
                    for W in ww:
                        # Initial rejection uses mandatory targets only, independent of marks.
                        if any(h[i]==0 and (i in neighbours[s] or i==R and not compressed)
                               and all(s not in w or i in w for w in W)for s,i in permutations(V,2)):
                            continue
                        for marks in product(*opts):
                            if try_marks(VV,h,neighbours,faces,W,marks,compressed,heavy,control):
                                out=(A,h,tuple(tuple(sorted(v))for v in W),tuple(tuple(sorted(k))for k in marks))
                                assert out not in survivors
                                survivors.add(out)
    assert patterns==([245,693,726,286,0]if compressed else [2767,14157,32670,38610,15015])
    counts=Counter(len(w)for a,h,w,k in survivors)
    print(mode,control or 'base',patterns,[counts[i]for i in range(5)],flush=True)
    return survivors
def expected(mode):
    rows=set()
    marks=((),)*4
    for A in choose(E,2):
        if len(set(A[0]+A[1]))!=4:continue
        rows.add((A,(1,1,1,1),(),marks))
        rows.add(((),(1,1,1,1),A,marks))
        if mode=='combined':
            nonroot,=[e for e in A if 0 not in e]
            rows.add((A,(0,1,1,1),(nonroot,),marks))
    if mode=='combined':rows.add((E,(0,0,0,0),(),marks))
    return rows
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    tests={'ordinary':[('no_degree',138),('no_pair',30)],
           'exceptional':[('no_triangle',7),('no_absent',4),('no_pin',2),('no_positive',5)],
           'combined':[('no_transfer',7),('no_recheck',29)]}
    for mode,cases in tests.items():
        ref=run(mode)
        assert ref==expected(mode)
        for obj in sorted(ref):print('KEEP',mode,obj)
        for control,n in cases:
            more=run(mode,control)
            print('EXTRA',mode,control,len(more-ref),min(more-ref)if more-ref else None,flush=True)
            assert ref<more and len(more-ref)==n
    print('PASS all labelled survivors, eight relaxed conditions')
