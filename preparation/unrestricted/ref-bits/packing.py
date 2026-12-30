"""Finite controls for the lower bound, a general F reduction and two extremal examples."""
import os,sys,hashlib,time
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
from fractions import Fraction as Q
from math import comb
assert __debug__
start=time.process_time()
print('host',__import__('platform').system(),__import__('platform').release(),__import__('platform').machine(),sys.version.splitlines()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
print('sha script',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
def cdiv(x,y):return (x+y-1)//y
def extrema(m,n,a,k):
    N=n-a
    L=N-k
    t=cdiv(m,k+1)
    f=m+(L-1)*t
    g=m*L
    return (t,f),(cdiv(g,N),g)
cases=trials=0
for n in (1,2,4,8):
    for N,m in product(range(1,n+1),range(1,11)):
        a=n-N
        for k in range(N):
            # lengths > m can be clipped for this relaxed problem.
            (t,e),(T,E)=extrema(m,n,a,k)
            candidates=0
            wt,ws=m+1,m*N+1
            jointly=False
            for z in combinations_with_replacement(range(m+1),N):
                trials+=1
                if sum(z[:k+1])<m:continue
                candidates+=1
                wt=min(wt,z[-1])
                ws=min(ws,sum(z))
                if (z[-1],sum(z))==(t,e):jointly=True
            assert candidates and jointly and (wt,ws)==(t,e)
            length=[t-1]*((k+1)*t-m)+[t]*(N-((k+1)*t-m))
            assert (max(length),sum(length))==(t,e)
            # assign a distinct logical node per unit length
            idx=0;sets=[]
            for j in length:
                sets.append(set(range(idx,idx+j)))
                idx+=j
            assert min(len(set().union(*s))for s in combinations(sets,k+1))>=m
            # universal upper via one evaluation basis, circular schedule
            sets=[set()for _ in range(N)]
            for j in range(m*(N-k)):sets[j%N].add(j//(N-k))
            assert all(len(set().union(*s))==m for s in combinations(sets,k+1))
            assert max(map(len,sets))==T and sum(map(len,sets))==E and t<=T and e<=E
            cases+=1
print('relaxation and two designs PASS',cases,'parameter quadruples, sorted lists checked',trials)
assert extrema(9,32,3,3)[0]==(3,84)
assert next(b for b in range(10)if extrema(9,2**b,2**b//10,2**b//10)[0][0]==1)==7
print('m=9 n=32 a=k=3 and seven bits for one query PASS')
# For m disjoint supports, one evaluation is equivalent to a point from at most one class.
cases=trials=0
for n,m in product((1,2,4),range(1,6)):
    for a in range(n):
        N=n-a
        for k in range(N):
            T,E=extrema(m,n,a,k)[1]
            joint=False
            for fam in combinations_with_replacement(range(1<<m),N):
                trials+=1
                cost=sum(u.bit_count()for u in fam)
                w=max(u.bit_count()for u in fam)
                if cost>E and w>T:continue
                if min(sum((u>>j)&1 for u in fam)for j in range(m))<N-k:continue
                assert cost>=E and w>=T
                joint|=(cost,w)==(E,T)
            assert joint
            cases+=1
print('disjoint examples PASS',cases,'parameter quadruples, families checked',trials)
# Relative moment curve: exact rank, integer coordinates after row homogenization.
def gridrow(d,x):
    i,j,k,den=x
    assert min(i,j,k)>=0 and i+j+k<=den and den>0
    return [i**a*j**b*k**c*den**(d-a-b-c)for a in range(d+1)for b in range(d+1-a)for c in range(d-a-b+1)]
def curve(d,j,div):
    L=(d+1)**2
    return gridrow(d,(j*div**(L-1),j**(d+1)*div**(L-d-1),j**L,div**L))
def rank(a):
    rows={}
    for v in a:
        x=list(map(Q,v))
        for i in sorted(rows):
            if x[i]:
                t=x[i]
                x=[u-t*w for u,w in zip(x,rows[i])]
        if any(x):
            j=next(j for j,w in enumerate(x)if w)
            rows[j]=[w/x[j]for w in x]
    return len(rows)
for d in (1,2,3):
    M=comb(d+3,3)
    vtx=[(1,0,0,1),(0,1,0,1),(0,0,0,1)]
    S=[gridrow(d,x)for x in vtx+[(1,1,1,4),(1,1,1,4),(1,0,0,2)]]
    r=rank(S)
    m=M-r
    if not m:
        S=S[:2];r=2;m=M-r
    assert m>0
    N=m+2
    nodes=[curve(d,j,100)for j in range(1,N+1)]
    assert all(rank(S+list(t))==M for t in combinations(nodes,m))
    print('relative curve PASS degree',d,'known rank',r,'m',m,'nodes',N,'subsets',comb(N,m))
print('PASS CPU seconds',round(time.process_time()-start,2))
