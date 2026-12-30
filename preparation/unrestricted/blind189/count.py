"""Oriented lower-rank and shared-space census. Enumerate ordered types and quotient by permutations only at report time."""
from collections import Counter,defaultdict
from itertools import product,combinations
from math import comb
import os,platform,sys
if not __debug__:raise SystemExit('enable assertions')
print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
V=set(range(4)); pairs=list(combinations(V,2))
shape=Counter()
for bits in product([False,True],repeat=6):
 nonaxis=[e for e,t in zip(pairs,bits) if t]
 degrees=tuple(sorted(sum(i in e for e in nonaxis)for i in V))
 k=6-len(nonaxis)+sum(q>=2 for q in degrees)
 assert k>=4
 if k==4:shape[degrees]+=1
assert shape=={(1,1,1,1):3,(1,1,1,3):4,(3,3,3,3):1}
print('PASS local shape lower bound and equality cases',shape)
for sources in [2,3]:
 configs=[]
 for bits in product([False,True],repeat=6):
    axes=[e for e,t in zip(pairs,bits) if t]
    targets={j for i in range(sources)for j in V-{i} if tuple(sorted((i,j)))not in axes}
    if len(axes)+len(targets)<=3:configs.append((axes,targets))
 assert configs==([([(0,1)],{2,3})]if sources==2 else [])
 print('PASS active sources with z=0, D<=3:',sources,configs)
def assess(s):
 d,e,f,m,o,r,u=[s.count(t)for t in 'defmoru']
 g=d+o+u
 base=160+sum(dict(d=6,e=4,f=6,m=4,o=7,r=4,u=5)[t]for t in s)
 arank=[4+e-f,2*e+r+(r+1)//2,2*e+r+2*(m>0)+(m>0 and g>0)]
 if not m and 2<=r<=3:arank.append(3+e-f+r)
 a=max(arank)
 b=max(3+r+2*m,(6-d)*(o==0))
 pre=base+a+b
 if m==r==1 and u==2:b=max(b,7)
 old=base+a+b
 # Additional oriented arguments in the review
 if r and not m:arank.append(2*e+r+1+g)
 if m:arank.append(2*e+r+2+g)
 if m>=2 or (m and r==3):arank.append(2*e+r+3)
 ao=max(arank)
 oriented=base+ao+b
 if oriented>=190:return pre,old,oriented,'-',oriented
 assert old==oriented==189 and a==ao
 assert e+r+o>=1 or m>=2  # the 4+e-f bound holds on M itself in these cases
 # Any remaining D+z is paid after removing d,m,r,o.
 K=4-d-m-r-o
 t=b-r-2*m
 assert t in (3,4)
 # z=0 analysis using E_i + 41/112 B_i + H
 zero=base+max(ao,2*e+2*r+m+g+(m+1)//2)+b
 if zero<190:assert (K,t)==(3,3) and o==1
 if K>=1 and t==3:return pre,old,oriented,'A',190
 if K==2 and t==4:
    assert r==2 and not m+d+o
    assert ao==2*e+r+1+u
    return pre,old,oriented,'B',190
 assert K==0 and t==3 and r==4 and ao==6
 return pre,old,oriented,'C',190
table={}
for c in product('defmoru',repeat=4):
 s=''.join(sorted(c));row=assess(c)
 assert table.setdefault(s,row)==row
assert len(table)==comb(10,4)==210
stages=['pre-mruu','reviewstatic','oriented','analytic','with shared argument']
for k in range(5):print(stages[k],dict(sorted(Counter(v[k]for v in table.values()).items())))
assert [s for s,v in table.items()if v[0]<189]==['mruu']
assert min(v[1] for v in table.values())==189
assert min(v[4] for v in table.values())==190
for typ in 'ABC':
 print(typ,*sorted(s for s,row in table.items()if row[3]==typ))
print('PASS 2401 ordered types, 210 unordered, minimum lower bound 190 after analytic exclusions')
