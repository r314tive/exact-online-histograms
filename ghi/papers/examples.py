"""Independent exact arithmetic for the examples in the two draft notes.
Python 3.11+. No data files, packages or solver. These checks do not prove
the general stochastic order or the transfer of prices to real policies.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate,combinations_with_replacement,product
from math import comb,prod,factorial
import sys

def ways(x):
    return factorial(sum(x))//prod(factorial(i) for i in x)

def hist(n,m):
    for w in combinations_with_replacement(range(m),n):
        yield tuple(w.count(j) for j in range(m))

def means():
    curvature=mean=Q(0)
    count=0
    for n in range(5,15):
        for x in hist(n,5):
            if min(x)==0:continue
            count+=1
            g=prod(sorted(x)[:-1])
            v=Q(ways(x)*g,5**n*comb(n+1,5))
            mean+=v
            curvature+=25*v*(x[0]+x[1]-(x[0]-x[1])**2)/4
    assert (count,mean,curvature)==(2002,Q(3035774897,47607421875),Q(19243825422,22216796875))
    assert curvature/mean==Q(288657381330,21250424279)
    print('PASS positive compositions',count,'mean',mean,'quadratic loss',curvature,'relative',curvature/mean)
    g=Q(4,5)**10*Q(1,20)**4*ways([10,1,1,1,1])
    assert g>Q(1,64)==5**5*Q(4,5)*Q(1,20)**4
    print('PASS cover witness',g,'exceeds',Q(1,64))

def order(row):
    return tuple(accumulate(sorted(row,reverse=True)))
def uppers(points):
    # The unions of principal filters are exactly the upper sets.
    found={0}
    for y in points:
        mask=sum(1<<j for j,x in enumerate(points) if all(b<=a for b,a in zip(y,x)))
        found|={m|mask for m in found}
    return sorted(found)

def schedules():
    n,k=14,5
    def insert(q,i):
        return tuple(sorted(q[:i]+(q[i]+1,)+q[i+1:],reverse=True))
    start=(1,)*k
    final=Counter()
    num=0
    cells=0
    for schedule in combinations_with_replacement(range(1,k+1),n-k):
        num+=1
        mass={start:factorial(k)}
        for j,r in enumerate(schedule,1):
            after=Counter()
            for y,v in mass.items():
                assert sum(y)==k+j-1 and y[r:]==(1,)*(k-r)
                # Same sorted shape whether the missing ones were temporarily
                # present or were added only on their true discovery steps.
                for i in range(r):
                    child=insert(y,i)
                    opened=child[:r]+(0,)*(k-r)
                    assert order(opened)==tuple(min(j+r,z) for z in order(child))
                    assert sum(opened)==j+r
                    after[child]+=v
                    cells+=1
            mass=after
        assert sum(mass.values())==factorial(k)*prod(schedule)
        final.update(mass)
    assert (num,len(final),sum(final.values()))==(715,23,4809004200)
    via_expansion=Counter()
    for x in hist(n,k):
        if min(x):via_expansion[tuple(sorted(x,reverse=True))]+=ways(x)
    assert final==via_expansion
    grade=uppers(list(map(order,final)))
    assert (cells,len(grade))==(121415,53)
    print('PASS schedules',num,'rank moves',cells,'endpoints',len(final),'filters',len(grade),'words',sum(final.values()))
    c=Q(sum(final.values()),k**n)
    assert c==Q(192360168,244140625)
    z=Q(factorial(n)//factorial(n-k),k**k*(n-k+1))/c
    assert z==Q(78125,8007)
    print('PASS coverage',c,'best product factor',z)

def conditioned():
    def compare(p):
        q={x:ways(x)*prod(a**j for a,j in zip(p,x)) for x in hist(6,3) if min(x)}
        return Q(sum(v for x,v in q.items() if max(x)==4),sum(q.values()))
    a,b=compare((90,9,1)),compare((90,5,5))
    print('conditional (4,1,1)',a,b)
    assert (a,b)==(Q(72973,90910),Q(2917,3630)) and a<b
    def coincide(p):
        mass=[0,0]
        for w in product(range(3),repeat=5):
            if len(set(w))==3:mass[w[0]==w[1]]+=prod(p[i] for i in w)
        return Q(mass[1],sum(mass))
    assert (coincide((3,2,1)),coincide((1,1,1)))==(Q(15,61),Q(6,25))
    # Exactly k seen so far, N additional letters, each with m choices.
    def tail(N,k,m=5):
        return sum((-1)**i*comb(m-k,i)*(m-i)**N for i in range(m-k+1))
    steps=[Q(tail(8,k),tail(9,k)) for k in (2,3)]
    assert steps==[Q(35574,204205),Q(133057,724260)] and steps[0]<steps[1]
    print('PASS early coincidence 15/61 vs 6/25, one-step comparison',*steps)

def all_three_letter_starts():
    # Uniform size-three samples, integer unit 1/20. Exhaust all
    # compulsory ordered starts and every ordered continuation of length two.
    answers=list(hist(3,3))
    def law(w):
        den=comb(len(w),3)
        assert 20%den==0
        p=tuple(20//den*prod(comb(w.count(i),x) for i,x in enumerate(v)) for v in answers)
        assert sum(p)==20
        return p
    def common(xs):
        return sum(map(min,zip(*xs)))
    table={}
    quota=0
    for start in product(range(3),repeat=3):
        prefix=tuple(sorted(start.count(i) for i in range(3)))
        s4=common([law(start+(i,)) for i in range(3)])
        s5=[common([law(start+(i,j)) for j in range(3)]) for i in range(3)]
        both=common([law(start+u) for u in product(range(3),repeat=2)])
        x=s4,min(s5),both
        assert table.setdefault(prefix,x)==x
        for i,j in product(range(3),repeat=2):
            assert 20-s4-s5[i]+both<=9
            quota+=1
    assert quota==243
    assert table=={(0,0,3):(5,8,2),(0,1,2):(5,8,2),(1,1,1):(10,10,6)}
    print('PASS 243 three-letter words, upper bound 9/20 on reading all five')

def short_price():
    levels={(1,3,5):-2,(1,4,4):3,(2,2,5):2,(2,3,4):-1,(3,3,3):2}
    def price(z):
        if sum(z[:3])!=9:return 0
        if min(z[:3])==0:return -3
        return levels.get(tuple(sorted(z[:3])),0)
    lines=0
    for z in hist(8,5):
        assert sum(price(tuple(i+(k==j) for k,i in enumerate(z))) for j in range(5))<=0
        lines+=1
    counts=Counter()
    num=den=0
    for z in hist(9,5):
        if not price(z):continue
        x=(*z[:3],z[3]+2,z[4]+3)
        score=prod(x)+prod(sorted(x)[:-1])
        num+=price(z)*score*ways(z)
        den+=max(price(z),0)*ways(z)
        if min(z[:3])>0:counts[tuple(sorted(z[:3]))]+=ways(z)
    assert [counts[t] for t in levels]==[3024,1890,2268,7560,1680]
    assert (lines,num,den)==(495,45360,13566)
    assert Q(num,3003*den)==Q(360,323323)
    print('PASS short dual',lines,'lines, numerator',num,'mass',den,'lower bound',Q(num,3003*den))

def path_test(n,k):
    total=Counter()
    tilted=Counter()
    for w in product(range(k),repeat=n):
        if len(set(w))!=k:continue
        x=[0]*k
        key=()
        for a in w:
            x[a]+=1
            key+=order(x)[:-1]
        total[key]+=1
        tilted[key]+=prod(1+a for a in w)
    paths=list(total)
    sets=uppers(paths)
    entire=(1<<len(paths))-1
    def weight(mask,c):
        return sum(c[x] for i,x in enumerate(paths) if mask>>i&1)
    sizes={m:weight(m,total) for m in sets}
    for m in sets:
        for j in sets:
            assert sizes[m&j]*sizes[entire]>=sizes[m]*sizes[j]
        difference=weight(m,tilted)*sizes[entire]-sizes[m]*sum(tilted.values())
        strict=k>=2 and n-k>=2 and 0<m<entire
        assert (difference>0 if strict else difference==0),(n,k,m)
    return len(paths),len(sets)

def main():
    if not __debug__ or sys.version_info<(3,11):
        raise SystemExit('Use python3 -IBS examples.py with CPython 3.11+')
    means()
    schedules()
    conditioned()
    short_price()
    all_three_letter_starts()
    entries={(n,k):path_test(n,k) for n in range(1,7) for k in range(1,n+1)}
    print('PATH checks n=6',[(k,entries[6,k]) for k in range(1,7)])
    assert entries[6,3]==(31,449) and sum(y*y for _,y in entries.values())==219466
    print('PASS conditional paths',len(entries),'cases,',sum(y*y for _,y in entries.values()),'ordered filter pairs')

if __name__=='__main__':main()
