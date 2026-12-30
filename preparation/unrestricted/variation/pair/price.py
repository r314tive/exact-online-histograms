"""Price of the labels whose conditional output differs at two p, with q fixed.
Usage: nice -n 15 python3 -IBS price.py 1,0,0,0 3/16,5/16,1/4,1/4
No third-party packages, solver or search needed.
"""
from fractions import Fraction as Q
from itertools import combinations
import sys
if not __debug__:raise SystemExit('enable assertions')
I={1,2,3,4}
def parse(t):
    x=tuple(map(Q,t.split(',')))
    if len(x)!=4 or min(x)<0 or sum(x)!=1:raise ValueError(t)
    return dict(zip(sorted(I),x))
def diff(p,u):
    return {i:p[i]-u[i] for i in I}
def distance(p,u):
    return sum(abs(x)for x in diff(p,u).values())/2
def one(p,u,i):
    d=diff(p,u);J=I-{i}
    if max(abs(d[i]+d[j])for j in J)>Q(7,8):return False
    r=max(d[j]for j in J);s=min(d[j]for j in J)
    return (p[i]+max(2*r,r-s,*(u[j] for j in J))<=Q(7,4) and
            u[i]+max(-2*s,r-s,*(p[j] for j in J))<=Q(7,4))
def two(p,u,i,j):
    d=diff(p,u)
    if abs(d[i]+d[j])>Q(7,8):return False
    for k in I-{i,j}:
        if max(abs(d[k]),abs(d[i]+d[k]))>Q(3,4):return False
    return max(2*d[i]+p[j],-2*d[i]+u[j],2*d[j]+p[i],-2*d[j]+u[i])<=Q(7,4)
def solution(p,u):
    assert set(p)==set(u)==I
    assert min(min(p.values()),min(u.values()))>=0 and sum(p.values())==sum(u.values())==1
    D=distance(p,u)
    if not D:return 0,()
    if D<=Q(3,4):
        if D<=Q(3,8):
            for h in sorted(I):
                if p[h]==u[h] and 2*D+p[h]<=1:return 6,(h,)
        return 8,()
    for i,j in combinations(sorted(I),2):
        if two(p,u,i,j):return 10,(i,j)
    for i in sorted(I):
        if one(p,u,i):return 11,(i,)
    return 12,()
if __name__=='__main__':
    a,b=map(parse,sys.argv[1:])
    n,c=solution(a,b)
    print('distance',distance(a,b),'price',n)
    if n==6:print('frozen index',*c)
    if n in (10,11):print('indices meeting the 3/4 criterion',*c)
