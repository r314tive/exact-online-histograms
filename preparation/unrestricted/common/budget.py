"""Audit the two-slack reduction without an analytic lumped exclusion.

This program enumerates consequences, not the geometric inputs.  In
particular, the two-r and four-r obstructions are in the paper.
"""
from collections import Counter
from itertools import product,combinations
import os, platform, sys
if not __debug__: raise RuntimeError("Enable assertions")
print(platform.platform(),sys.version,"nice",(os.nice(0) if hasattr(os,'nice') else 'n/a'))
def certificate(s):
    d,e,f,m,o,r,u=[s.count(x)for x in "defmoru"]
    g=d+o+u
    k=e+f+u
    assert k==4-d-o-r-m
    base=160+4*(e+m+r)+5*u+6*(d+f)+7*o
    ell=2 if m or r>=3 else int(bool(r))
    t=max(3,6-d-r-2*m if not o else 0)
    a=2*e+r+g+ell
    b=r+2*m+t
    N=base+a+b
    assert N==184+d+2*o+ell+t>=189
    if N>=190:return "basic",N
    if m+r==4 and m:
        assert ell<3
        return "dense",N
    if k>=3:
        assert t<4
        return "axes",N
    if t==3 and k:
        assert m+r and ell < r+m+(m+1)//2
        return "lift",N
    if t==4:
        assert (r,k,d,o,m,ell)==(2,2,0,0,0,1)
        return "two",N
    assert t==3 and r==4 and ell==2
    return "four",N
data={}
for word in map(''.join,product('defmoru',repeat=4)):
    s=''.join(sorted(word));v=certificate(word)
    assert data.setdefault(s,v)==v
assert len(data)==210
print("PASS counts with only the basic inequalities",sorted(Counter(n for _,n in data.values()).items()))
for reason in ("dense","axes","lift","two","four"):
    cases=sorted(w for w,(r,n)in data.items() if r==reason)
    print("width 189",reason,len(cases),' '.join(cases))
assert sorted(w for w,(r,n)in data.items()if r=="two")==["eerr","efrr","erru","ffrr","frru","rruu"]
assert sorted(w for w,(r,n)in data.items()if r=="four")==["rrrr"]
# Number of axes plus distinct forced centres in their absence.
edges=set(combinations(range(4),2))
for k,low in [(2,3),(3,4),(4,4)]:
    sets=[]
    for mask in product([0,1],repeat=6):
        axes={e for e,a in zip(sorted(edges),mask)if a}
        targets={j for i in range(k)for j in range(4) if j!=i and tuple(sorted([i,j]))not in axes}
        sets.append(len(axes)+len(targets))
    assert min(sets)>=low
    print("PASS axes plus centres",k,"sources",min(sets),"minimum",sets.count(min(sets)),"minimisers")
print("PASS scalar reduction: 2401 assignments, 210 multisets, six two-r and one four-r analytic exclusions")
