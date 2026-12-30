"""Exact distributions on words for one distinguished letter, for Figure 2.

Under p=(a,b,b,b,b)/(a+4b), the five possible multiplicities of the
distinguished letter are mixed equally for each sorted state and score.
The last letter need not be sampled. It cannot change the cost at step 15.
"""
from collections import Counter
from fractions import Fraction as Q
import hashlib
from math import comb,prod
from pathlib import Path
import sys
S=72072
M=5**14
HASH='436b70bb00dfe69ffa4595ba67bf71c2a2b79a9bad8a6068c7438baab03d32d0'

def grid():
    x={((0,0,0,0,0),0):1}
    for n in range(14):
        y=Counter()
        for (u,s),ways in x.items():
            value=s+prod(u[:-1])*(S//comb(n+1,5) if n>=5 else 0)
            for i,j in enumerate(u):
                if i and j==u[i-1]:continue
                v=(*u[:i],j+1,*u[i+1:])
                y[tuple(sorted(v)),value]+=ways*u.count(j)
        x=y
        assert sum(x.values())==5**(n+1)
    final=Counter()
    for (u,s),ways in x.items():
        v=s+prod(u[:-1])*24
        for k in u:final[v,k]+=ways
    return final

def hist(grid,a,b):
    ans=Counter()
    for (score,k),mass in grid.items():ans[score]+=mass*a**k*b**(14-k)
    assert sum(ans.values())==5*(a+4*b)**14
    return ans

def dist(a=8,b=3):
    f=grid()
    u,p=hist(f,1,1),hist(f,a,b)
    raw=''.join(f'{s},{c}\n' for s,c in sorted(u.items())).encode('ascii')
    assert hashlib.sha256(raw).hexdigest()==HASH
    cu,cp=sum(u.values()),sum(p.values())
    product=Q(5**5*a*b**4,(a+4*b)**5)
    uu=pp=0
    data=[]
    for z in sorted(u,reverse=True):
        if z>0:
            uu+=u[z];pp+=p[z]
            U,P=Q(uu,cu),Q(pp,cp)
            data.append((z,U,P,P/U))
    assert len(data)==8034 and data[-1][1]==Q(192360168,244140625)
    assert all(r[3]<=data[-1][3] for r in data)
    assert data[0][3]==product**2*125*(b**4+4*a*b**3)/(a+4*b)**4
    return data[::-1],product

def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    records,R=dist()
    assert R==Q(81,128)
    print('PASS 8034 strictly positive levels, uniform weight file SHA256',HASH)
    print('R',R)
    ratios=[]
    for t in (Q(1,3003),Q(1,10),Q(1,4),Q(15241,36036)):
        z,u,p,r=next(row for row in records if row[0]>=t*S)
        print('threshold',t,'tick',z,'uniform',u,'tilted',p,'ratio',r)
        ratios.append(r)
    assert ratios==[Q(17844191433,22389194752),Q(66357839871,120108875776),
                    Q(2112236408943,3397520457728),Q(1240029,4194304)]
    assert ratios[3]<ratios[1]<ratios[2]<R<ratios[0]
    print('PASS tail ratio is not monotone')
    print('PASS coverage ratio maximum, upper endpoint formula and identical word counts')
if __name__=='__main__':main()
