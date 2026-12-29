"""Finite checks for the paper. Exact arithmetic, no copied table of witnesses."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,prod

def det(rows):
    a=[[Q(x) for x in row] for row in rows]
    n=len(rows)
    assert all(len(row)==n for row in rows)
    d=Q(1)
    for k in range(n):
        pos=next((i for i in range(k,n) if a[i][k]),None)
        if pos is None: return Q(0)
        if pos!=k:
            a[pos],a[k]=a[k],a[pos]
            d=-d
        d*=a[k][k]
        for i in range(k+1,n):
            if a[i][k]:
                h=a[i][k]/a[k][k]
                for j in range(k,n):a[i][j]-=h*a[k][j]
    return d

def value(w,x=Q(0)):
    for bit in w[::-1]:
        x=1-x/2 if bit=='1' else x/2
    return x

def H(w):
    l,_,r=w.partition('2')
    return (value(l)-value(r))**2

def poly(u):
    l,sep,r=u.partition('2')
    if not sep:
        a=value(l)
        b=value(l,Q(1))-a
        return [1,a*a,2*a*b,-2*a,b*b,-2*b,1,0,0]
    a=value(l)-value(r)
    b=value(r)-value(r,Q(1))
    return [1,a*a,0,0,0,0,0,2*a*b,b*b]

def mono(v):
    l,_,r=v.partition('2')
    x,y,z=value(l),value(r),value(v)
    return [1,x,y,x*x,x*y,y*y,z,z*z]

A=['','0','1','00','01','10','2','12','20']
B=['','1','01','21','021','121','201','0021']
da=det([poly(u) for u in A])
db=det([mono(v) for v in B])
dh=det([[1]+[H(u+v) for v in B] for u in A])
print('anchor det',da,'suffix det',db,'direct H det',dh)
assert da==Q(-9,128) and abs(db)==Q(3,4096) and da*db==dh
for a,b in [(Q(20,21),Q(-1,21)),(Q(1,6),Q(1,21))]:
    assert det([[1]+[a+b*H(u+v) for v in B] for u in A])==dh*b**8
for i in range(5):
    for u in map(''.join,product('0123',repeat=i)):
        for v in B:
            assert H(u+v)==sum(x*y for x,y in zip(poly(u)[1:],mono(v)))

def counts(d,n=4):
    if n==1:
        yield (d,)
    else:
        for i in range(d+1):
            for v in counts(d-i,n-1):yield (i,)+v

def rows(d1,d2):
    return [u for d in range(d1,d2+1) for u in counts(d)]

def at(s,ii):
    result=[0]*4
    for i,c in zip(ii,s): result[i%4]=int(c)
    return tuple(result)

def cycle(s):
    return [at(s,range(i,i+len(s))) for i in range(4)]

def positive(j):
    words=rows(0,2)
    if j==10: words+=rows(3,3)
    else:
        words+=cycle('4')
        words+=[at('31',(i,k)) for i in range(4) for k in range(4) if i!=k]
        words+=cycle('211' if j<14 else '311')
        if j==13: words+=cycle('123')
        if j==14:
            words+=[at('34',pair) for pair in combinations(range(4),2)]
            words+=cycle('133')
    assert len(set(words))==len(words) and max(map(sum,words))<=j-7
    seen=set()
    selected=[]
    for u in words:
        new=[]
        for v in product(*(range(1+x) for x in u)):
            if sum(v)>5 or v in seen:continue
            seen.add(v)
            new.append(comb(j+1-sum(u),5-sum(v))*prod(comb(x,y) for x,y in zip(u,v)))
        p=0
        for num in sorted(new,reverse=True):
            p+=num
            if 21*p>comb(j+1,5): break
        assert p*21>comb(j+1,5),(j,u,new,p)
        selected.append(p)
    return len(words),min(selected)

def quiet(j):
    pts=rows(2,j-5)
    piv=rows(2,5)
    if j>=11:piv+=cycle('42')
    if j>=12:piv+=cycle('52')[:1]
    assert set(piv)<=set(pts)
    def test(u):
        out=[prod(comb(x,y) for x,y in zip(u,v)) for v in rows(2,5)]
        if j>=11:out+=[x*prod(sum(u)-a for a in range(2,6)) for x in u]
        if j>=12:out+=[prod(sum(u)-a for a in range(2,7))]
        return out
    d=det([test(u) for u in piv])
    assert d
    allsupports={}
    for s in range(15-j):
        for p in counts(s,5):
            for u in pts:
                z=tuple(x+y for x,y in zip((j-sum(u),)+u,p))
                r=min(prod(z[:a]+z[a+1:]) for a in range(5))-prod(z[1:])
                if not r: continue
                assert r==-1 and z[0]==5 and sorted(z[1:])==[1,1,1,6]
                if j>=11:
                    assert s==14-j and not p[0] and u not in piv
                    assert u not in allsupports
                    allsupports[u]=p
    return len(piv),len(set(allsupports.values())),d

tot_z=tot_p=0
for j in range(10,15):
    p,m=positive(j)
    z,c,d=quiet(j)
    print(f'j={j} quiet={z}+{c} det={d} positive={p} event minimum={m}/{comb(j+1,5)}')
    assert (z+c,p,m)==[(121,35,28),(145,35,56),(136,35,72),(130,39,96),(127,45,144)][j-10]
    tot_z+=z+c;tot_p+=p
assert (tot_z,tot_p)==(659,189)
q,s,c=Q(1,6),Q(2,7),Q(1,21)
bounds=[s-q-c,Q(20,90)-c]
print('extra directions, margins at j=7 and for degree two at j=9:',*[str(v) for v in bounds])
assert min(bounds)>0
assert all(Q(5,j+1)-c>0 for j in range(8,10))
print('extra middle level, determinant upper open',-c*(1-s),'lower only',(1-c)*c,'or greater')
assert 1210+tot_z+tot_p==2058
assert 1210+tot_z+tot_p+10+2==2070
# Nonzero margins under the weak hypothesis, via the seventh skip.
for j in [8,9]:
    zero=Q(comb(j-1,5),comb(j+1,5))
    margin=s-c-zero
    assert margin=={8:Q(1,14),9:Q(1,63)}[j]
    print(f'weak extra 4 rows at j={j} via seventh skip, all-zero capacity={zero} margin={margin}')
assert 1210+tot_z+tot_p+10+2+4+4==2078
assert 1210+tot_z+tot_p+10+2+4+4+1==2079
for N in range(22,120):
    assert 1210+19+tot_z+tot_p+5+9+len(range(3,N-20+1))==N+2069
print('All checks passed')
