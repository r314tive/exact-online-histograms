"""Finite deductions only, independent of all previous scripts."""
from itertools import combinations as choose,combinations_with_replacement as multisets
from collections import Counter
import os,sys,platform,hashlib,pathlib
if not __debug__:raise SystemExit('enable assertions')
print(sys.version,platform.platform(),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
src=pathlib.Path(__file__).resolve().parents[2]/'unrestricted/common/common.tex'
print(hashlib.sha256(src.read_bytes()).hexdigest())
I=range(4)
edges=list(choose(I,2))
shape=Counter()
for mask in range(64):
    rem=[edge for k,edge in enumerate(edges) if mask>>k&1]
    deg=sorted(sum(t in edge for edge in rem) for t in I)
    lower=6-len(rem)+sum(d>=2 for d in deg)
    assert lower>=4
    if lower==4:shape[tuple(deg)]+=1
assert shape=={(1,1,1,1):3,(3,3,3,3):1,(1,1,1,3):4}
print('PASS local rank 4 shapes',shape)
for k in range(1,5):
    minD=min(6-len(off)+len({j for i in range(k) for j in I if i!=j and tuple(sorted((i,j))) in off})
      for n in range(7) for off in choose(edges,n))
    print('z=0, K',k,'D lower',minD)
    if k>=3:assert minD>=4
def bounds(K,D,z):
    return not K or (D>=2 and (z>=2 or D>=3) and (K<3 or D+z>=4))
num=0
rough=set();strict=set();strict0=set()
for cl in multisets('defmoru',4):
    num+=1
    d,e,f,m,o,r,u=map(cl.count,'defmoru')
    g=d+o+u
    core=160+4*(e+m+r)+5*u+6*(d+f)+7*o
    for a in range(4+e-f,190-core):
      assert 4+e-f==2*e+r+g+m
      for b in range(3+2*m,190-core-a):
        N=core+a+b
        for s in range(b+1):
         for z in range(s+1):
            if b<3+2*m+s-z or (not o and b<6-d+s-z):continue
            if not any(bounds(4-d-o,D,z) for D in range(b-s+1)):continue
            if N<=186:
                rough.add((''.join(cl),a,b))
                assert N==186 and a==4 and b==6 and m+r==4 and m<=1
                assert (m==1 and 2+r>a) or (r==4 and r+1>a)
            t=b-r-2*m; c=a-2*e-r-g
            ell=2 if m or r>=3 else int(bool(r))
            if t<3+s-z or c<ell:continue
            assert N==184+d+2*o+c+t==189 and c==ell and s==z
            strict0.add((''.join(cl),a,b))
            if m and m+r==4 and c<3:continue
            K=e+f+u
            for D in range(t-s+1):
                if not bounds(K,D,z):continue
                if s==0 and a<2*e+2*r+m+g+(m+1)//2:continue
                B=r==2 and m==d==o==0 and K==2 and c==1 and t==4 and a==2*e+u+3
                C=r==4 and c==2 and t==3 and a==6
                assert B or C, (cl,a,b,s,z,t,D)
                if B and s>=2:assert D==z==2
                if C:assert s<=3
                strict.add((''.join(cl),a,b,s,z,D))
assert num==210 and len(rough)==2
print('PASS',num,'class multisets, rough before final extra private dimension',sorted(rough))
print('PASS strict N<=189 before last E and act bounds',len(strict0),sorted(strict0))
print('PASS strict N<=189 survivors B,C (class,a,b,s,z,D), relaxed integer bounds only',len(strict),sorted(strict))
print('Not a proof of real-rank inequalities or realizability.')
