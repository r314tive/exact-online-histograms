"""Five-letter public-clock witness. Exact rational rows embedded, no solver needed."""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from operator import and_

I=range(5)
u=(1,)*5
def add(q,i,n=1):return q[:i]+(q[i]+n,)+q[i+1:]
def old(q,d):return add(q,d,-1)
def h(i,j):return add(old(u,i),j)
def allhist(n):return [tuple(w.count(i) for i in I) for w in combinations_with_replacement(I,n)]
H=allhist(5)
S=lambda y: ('S',y)
P=lambda w: ('P',w)
U=lambda i: P(old(u,i))
G=lambda v: ('G',v)
L=lambda v: ('L',v)
unit=lambda x:Counter({x:1})

def lin(*terms):
    out=Counter()
    for c,q in terms:out.update({x:c*v for x,v in q.items()})
    return out

def norm(row,expect=None):
    n=row.total()
    assert n>0 and min(row.values())>=0 and (expect is None or n==expect),(n,expect,-row)
    return Counter({x:v*Q(1,n) for x,v in row.items() if v})

def base(q,b,t):
    rd=Counter({add(old(q,d),b):n for d,n in enumerate(q) if n and not(q==u and d==b)})
    return Counter({q:t+int(q==u)}),rd

# Weights below have total 56 per middle state unless specified otherwise.
@cache
def decoder(q):
    out=Counter({S(q):3+int(q==u)})
    out.update(B if q==u else {P(old(q,d)):n for d,n in enumerate(q) if n})
    return out

@cache
def ordinary(q,b):
    sk,rd=base(q,b,2)
    return lin(*((v,decoder(y)) for y,v in (sk+rd).items()))

def mask(b):
    out=lin((12,unit(S(u))),(3,B),(2,unit(Gv(b))))
    for d in I:
        if d!=b:out[S(h(d,b))]+=3
    for d,e in combinations([x for x in I if x!=b],2):out[P(old(h(d,b),e))]+=3
    return out

# Absorb the 35 prepared rows with support at most two into the skip rows.
@cache
def bundle(y):
    return unit(S(y))+Counter({P(old(y,d)):Q(n,3) for d,n in enumerate(y)
                                 if n and old(y,d).count(0)>=3})

J=0
def g(i):return 0 if i<=2 else 1
def pair(t):return [1,2] if t==0 else [3,4]
Z=lambda t:('Z',t)

B=Counter({G(0):1,G(1):1,G(2):2})
def Gv(i):return G(2 if i==J else g(i))
def basis(t):
    if t[0]=='Z':return lin((1,unit(G(t[1]))),(Q(4,3),unit(G(2))),(-Q(1,3),B))
    return unit(t)
def pack(row):
    return Counter({k:x*(bundle(k[1]).total() if k[0]=='S' else 1) for k,x in row.items()
            if x and (k[0]!='P' or k[1].count(0)<3)})
def Y(i,b):
    if b==i:return norm(unit(S(u))+B,5)
    y=h(i,b)
    if J not in (i,b):return norm(Counter({U(i):3,S(y):6})+Counter({P(old(y,t)):3 for t in I if t not in (i,b,J)}),15)
    return norm(Counter({U(i):6,S(y):18})+Counter({P(old(y,t)):7 for t in I if t not in (i,b)}),45)
def flexrow(t,c):
    tag,g0=t
    if tag=='G':
        if g0==2:return Counter({U(x):Q(1,4 if c==J else 3) for x in I if x not in (J,c)})
        outs=[x for x in pair(1-g0) if x!=c]
        if c==J:return Counter({U(x):Q(1,2) for x in outs})
        p=Q(1,3) if c in pair(g0) else Q(2,3)
        return Counter({U(J):p})+Counter({U(x):(1-p)/len(outs) for x in outs})
    if tag=='L':
        return lin((Q(3,16),Counter({U(J):Q(16,3),**{U(x):4 for x in pair(1-g0)}})),(-Q(3,2),flexrow(G(g0),c)))
    if tag=='Z':
        return lin(*((Q(v),flexrow(k,c)) for k,v in basis(t).items()))
    i=g0
    if tag in ('K','H'):
        a=Counter({U(i):0 if c==i else 1 if c==J else Q(4,3)})
        for d in I:
            if d not in (i,J):a[P(old(h(i,J),d))]=Q(1+(c==i)-(c==d),3)
        if tag=='K':return lin((Q(1,2),a))
        b=Counter({U(i):Q(4,3)})
        for d in I:
            if d not in (i,J):b[P(old(h(i,J),d))]=Q(2,3)
        return lin((Q(3,4),b-a))
    raise KeyError(t)
# Relabellings fix 0 and preserve the split {{1,2},{3,4}}.
from itertools import permutations
group=[(0,*v) for v in permutations((1,2,3,4)) if g(v[0])==g(v[1])]
def relabel(p,label):
    t,*args=label
    if t in ('A','V'):return (t,*(p[i] for i in args))
    if t=='C':return (t,p[args[0]],args[1])
    y,=args
    if t in ('S','P'):return (t,tuple(y[p.index(i)] for i in I))
    if t in ('K','H'):return (t,p[y])
    if t=='G' and y==2:return label
    assert t in ('G','Z','L')
    return t,g(p[1+2*y])
def mapped(p,key):
    label,b=key
    return relabel(p,label),p[b]
def transfer(p,row):
    return Counter({relabel(p,label):v for label,v in row.items()})

# Scaled exact rows, one representative per orbit of a label and a letter.
# The common positive denominator drops out when normalizing.
def parse(row):
    out=Counter()
    for item in row.split():
        name,n=item.split('=')
        t,y=name[0],name[1:]
        out[t,tuple(map(int,y)) if t in ('S','P') else int(y)]=int(n)
    return out
rows={}
templates={
    (('A', 0, 1), 0): "P02011=42 P02101=30 P02110=30 P12001=32 P12010=32 P12100=32 S02111=26 S11111=92 S12011=44 S12101=44 S12110=44",
    (('A', 0, 1), 1): "P01111=160 P02011=126 P02101=110 P02110=110 S02111=118 S03011=240 S03101=240 S03110=240",
    (('A', 0, 1), 2): "P01111=160 P01201=136 P01210=136 P02011=126 P02101=90 P02110=90 S01211=144 S02111=78 S02201=192 S02210=192",
    (('A', 0, 1), 3): "P01021=136 P01111=160 P01120=136 P02011=126 P02101=90 P02110=90 S01121=144 S02021=192 S02111=78 S02120=192",
    (('A', 1, 0), 0): "H1=64 K1=48 P10111=176 P20011=64 P20101=64 P20110=64 S20111=144 S30011=120 S30101=120 S30110=120",
    (('A', 1, 0), 1): "G1=24 K1=48 P20011=64 P20101=64 P20110=64 P21001=14 P21010=14 P21100=16 S11111=216 S20111=144 S21011=76 S21101=84 S21110=84 Z1=72",
    (('A', 1, 0), 2): "K1=48 P10111=216 P20011=64 P20101=126 P20110=126 S20111=212 S20201=96 S20210=96",
    (('A', 1, 0), 3): "K1=48 P10111=216 P20011=128 P20101=64 P20110=132 S20021=96 S20111=204 S20120=96",
    (('A', 1, 2), 0): "P00211=108 P10111=288 P10201=105 P10210=105 P20011=40 P20101=136 P20110=136 S10211=138 S20111=144 S20201=72 S20210=72",
    (('A', 1, 2), 1): "G0=145 G1=55 G2=88 P00211=396 P01201=176 P01210=176 P10201=264 P10210=264 P11200=176 S01211=528 S10211=484 S11111=616 S11201=330 S11210=330 Z0=303 Z1=597",
    (('A', 1, 2), 2): "P00211=76 P10111=28 P10201=56 P10210=56 S00311=80 S10211=76 S10301=38 S10310=38",
    (('A', 1, 2), 3): "P00121=64 P00211=36 P10021=8 P10111=96 P10120=40 P10201=24 P10210=24 S00221=64 S10121=48 S10211=44",
    (('A', 1, 3), 0): "P00121=105 P10021=108 P10111=288 P10120=99 P20011=136 P20101=40 P20110=136 S10121=138 S20021=57 S20111=144 S20120=93",
    (('A', 1, 3), 1): "G0=312 G1=503 G2=806 P00121=1365 P01021=780 P01120=1170 P10021=936 P10120=897 P11020=728 S01121=1872 S10121=1794 S11021=1014 S11111=1716 S11120=1170 Z0=1485 Z1=924",
    (('A', 1, 3), 2): "P00121=35 P00211=64 P10021=24 P10111=96 P10120=23 P10201=8 P10210=40 S00221=64 S10121=46 S10211=48",
    (('A', 1, 3), 3): "P00121=67 P10021=52 P10111=64 P10120=39 S00131=80 S10031=40 S10121=94 S10130=12",
    (('A', 1, 3), 4): "P00112=64 P00121=35 P10012=40 P10021=24 P10102=8 P10111=96 P10120=23 S00122=64 S10112=48 S10121=46",
    (('C', 1, 0), 0): "G0=288 G1=288 G2=576 P02011=36 P02101=39 P02110=39 P12001=84 P12010=84 P12100=72 P20011=104 P20101=104 P20110=104 P21001=16 P21010=16 P21100=16 S02111=144 S11111=864 S12011=150 S12101=150 S12110=150 S20111=144 S21011=144 S21101=144 S21110=144 S22001=27 S22010=27 S22100=78",
    (('C', 1, 0), 1): "G0=336 G1=144 G2=288 L0=128 P01111=160 P02011=204 P02101=231 P02110=231 P11011=204 P12001=147 P12010=147 P12100=120 S02111=432 S11111=576 S12011=204 S12101=150 S12110=150 S13001=90 S13010=90",
    (('C', 1, 0), 2): "G0=908 G1=704 G2=1424 P00211=528 P01111=1056 P01201=352 P01210=352 P02011=132 P02101=495 P02110=495 P10201=440 P10210=440 P11200=176 P12001=11 P12010=11 P12100=352 S01211=1056 S02111=528 S10211=528 S11111=2552 S11201=528 S11210=528 S12011=44 S12101=220 S12110=220 S12200=704",
    (('C', 1, 0), 3): "G0=3120 G1=2750 G2=5076 P00121=1872 P01021=1248 P01111=3744 P01120=1248 P02011=1170 P02101=507 P02110=1599 P10021=1560 P10120=1560 P11020=624 P12001=39 P12010=1183 S01121=3744 S02111=1872 S10121=1872 S11021=1872 S11111=9516 S11120=1872 S12011=858 S12020=2496 S12101=78 S12110=936",
    (('C', 1, 1), 0): "G0=48 G1=48 G2=64 P02011=6 P02101=18 P02110=18 P11011=96 P11101=96 P11110=96 P12001=64 P12010=64 P12100=64 P21001=48 P21010=48 P21100=48 S02111=22 S11111=4 S12011=52 S12101=52 S12110=52 S21011=48 S21101=48 S21110=48 S22001=64 S22010=64 S22100=64",
    (('C', 1, 1), 1): "G0=96 L0=128 P02011=162 P02101=178 P02110=178 P11011=288 P11101=192 P11110=192 P12001=288 P12010=288 P12100=288 S02111=170 S12011=288 S12101=288 S12110=288 S13001=240 S13010=240 S13100=240",
    (('C', 1, 1), 2): "G0=96 G1=48 G2=192 P01111=128 P01201=8 P01210=8 P02011=18 P02101=198 P02110=198 P11101=288 P11110=288 P11200=144 P12001=144 P12010=144 P12100=288 S02111=210 S11111=288 S11201=144 S11210=144 S12011=144 S12101=288 S12110=288 S12200=192 Z1=144",
    (('C', 1, 1), 3): "G0=144 G1=48 G2=288 P01021=8 P01111=128 P01120=8 P02011=162 P02101=54 P02110=198 P11011=288 P11020=144 P11110=288 P12001=144 P12010=288 P12100=144 S02111=210 S11021=144 S11111=288 S11120=144 S12011=288 S12020=192 S12101=144 S12110=288",
    (('V', 0, 1), 0): "G0=32 G1=32 G2=64 P01111=40 P02011=6 P02101=18 P02110=18 S02111=70 S11111=36 S12011=4 S12101=4 S12110=4",
    (('V', 0, 1), 1): "P01111=176 P02011=154 P02101=170 P02110=170 S02111=314",
    (('V', 0, 1), 2): "P00211=40 P01111=272 P02011=18 P02101=150 P02110=150 S02111=354",
    (('V', 0, 1), 3): "P00121=40 P01111=272 P02011=114 P02101=54 P02110=150 S02111=354",
    (('V', 1, 0), 0): "K1=144 P10111=192 P20011=440 P20101=440 P20110=440 S20111=576 S30011=360 S30101=360 S30110=360",
    (('V', 1, 0), 1): "G0=24 H1=32 P10111=88 P20011=64 P20101=64 P20110=64 P21001=82 P21010=82 P21100=80 S11111=120 S20111=144 S21011=68 S21101=60 S21110=60 Z0=72",
    (('V', 1, 0), 2): "H1=32 P00211=96 P10111=112 P10201=72 P10210=72 P20011=64 P20101=98 P20110=98 S10211=48 S20111=220 S20201=96 S20210=96",
    (('V', 1, 0), 3): "H1=32 P00121=96 P10021=72 P10111=112 P10120=72 P20011=96 P20101=64 P20110=92 S10121=48 S20021=96 S20111=228 S20120=96",
    (('V', 1, 2), 0): "P00211=12 P10111=48 P10201=45 P10210=45 S10211=98 S20201=40 S20210=40",
    (('V', 1, 2), 1): "G0=204 G2=16 P00211=132 P01201=176 P01210=176 P10111=440 P10201=264 P10210=264 P11200=176 S10211=572 S11111=792 S11201=198 S11210=198",
    (('V', 1, 2), 2): "P00211=36 P10111=76 P10201=32 P10210=32 S10211=68 S10301=42 S10310=42",
    (('V', 1, 2), 3): "P00211=44 P10111=40 P10201=24 P10210=56 S10211=100 S10220=64",
    (('V', 1, 3), 0): "P00121=13 P10021=44 P10111=48 P10120=47 S10121=98 S20021=45 S20120=33",
    (('V', 1, 3), 1): "G0=254 G1=624 G2=84 P00121=507 P01021=468 P01120=78 P10021=936 P10111=1560 P10120=975 P11020=520 S10121=1950 S11021=858 S11111=3276 S11120=702",
    (('V', 1, 3), 2): "P00121=45 P10021=24 P10111=40 P10120=57 S10121=98 S10220=64",
    (('V', 1, 3), 3): "P00121=45 P10021=36 P10111=40 P10120=49 S10031=40 S10121=50 S10130=68",
    (('V', 1, 3), 4): "P00121=45 P10021=56 P10111=40 P10120=25 S10022=64 S10121=98",
}
for key,encoded in templates.items():
    for perm in group:
        row=transfer(perm,parse(encoded))
        k=mapped(perm,key)
        first=rows.setdefault(k,row)
        assert first==row
assert len(rows)==240

def packet(i,j):
    if j:return unit(('A',i,j))
    return Counter({('A',i,j):Q(41,56),('X',i,i):Q(15,56)})
def enter(q,a):
    z=add(q,a)
    if q==u:skip=Counter({('M',):2})
    elif q.count(0)==1:skip=packet(q.index(0),q.index(2))
    else:skip=unit(('O',q))
    allstates=Counter()
    if min(z):
        j=z.index(2)
        if j==0:
            allstates['M',]=2
            for i in I:
                if i:allstates.update(packet(i,j))
        elif q==u or q.index(0)==0:
            allstates=Counter({('M',):2,('A',0,j):1,('C',j,1):3})
        else:
            allstates['C',j,0]=3
            for i in I:
                if i not in (0,j):allstates.update(packet(i,j))
    else:
        for d,n in enumerate(z):
            if not n:continue
            y=old(z,d)
            if y.count(0)>=2:allstates['O',y]+=n
            else:
                i,j=y.index(0),y.index(2)
                allstates['A',i,j]+=Q((56 if j else 41)*n,112)
                allstates['V',i,j]+=Q((41 if j else 46)*n,112)
                if j==0:allstates['X',i,i]+=Q(10*n,112)
                for t in I:
                    if t not in (i,j):allstates['X',i,t]+=Q(5*n,112)
        if z.count(0)==1 and z.count(2)==2:
            i=z.index(0)
            for t in I:
                if t!=i:allstates['X',i,t]-=Q(5,56)
            allstates['X',i,i]+=Q(20,56)
    allstates.subtract(skip)
    assert min(allstates.values())>=0 and allstates.total()==6-skip.total(),(q,a,-allstates,allstates.total())
    return skip,+allstates

def stop(label,b):
    tag,*p=label
    if tag=='O':return base(p[0],b,2)
    if tag=='M':return base(u,b,2)
    if tag=='X':return Counter(),unit(h(p[0],b))
    if tag=='C':
        j,sh=p
        reservoirs=[h(d,j) for d in I if d not in (0,j)] if sh else [u,u,h(0,j)]
        sk,rd=Counter(),Counter()
        for x in reservoirs:
            s,r=base(x,b,2)
            sk.update(s);rd.update(r)
        return sk,rd
    i,j=p
    sk,rd=base(h(i,j),b,2)
    sk,rd=lin((8,sk)),lin((8,rd))
    if tag=='A' and j==0:rd[h(i,b)]-=15
    if tag=='V':rd[h(i,b)]-=15 if j else 10
    return sk,rd

def packed(label,b):
    tag,*p=label
    if tag=='M':row=mask(b)
    elif tag=='O':row=pack(ordinary(p[0],b))
    elif tag=='X':
        i,t=p
        if b==i and t!=i:return norm(Counter({U(i):1,U(t):4}),5)
        return Y(i,b)
    else:row=rows[label,b]
    return norm(row)
def last(label,c):
    tag,y=label
    if tag=='S':
        row=bundle(y)
        return unit(y),Counter({add(w,c):v for (t,w),v in row.items() if t=='P'})
    if tag=='P':return Counter(),unit(add(y,c))
    row=flexrow(label,c)
    assert row.total()==1 and min(row.values())>=0
    return Counter(),Counter({add(w,c):v for (t,w),v in row.items()})
def build():
    index={x:i for i,x in enumerate(H)}
    def emit(labels,answers,transitions=None):
        rows=[];after={}
        def encode(q,lookup,n):
            return {str(lookup.setdefault(x,len(lookup))):str(v*Q(1,n)) for x,v in q.items() if v}
        for label in labels:
            row={}
            def put(prefix,b,s,r,lookup):
                n=s.total()+r.total()
                assert min([*s.values(),*r.values()])>=0
                x=encode(s,lookup,n)
                assert row.setdefault(prefix+'skip',x)==x
                row.setdefault(prefix+'read',[]).append(encode(r,lookup,n))
                return Q(s.total(),n)
            if transitions==packed:
                ds=[packed(label,b) for b in I]
                cap=reduce(and_,ds)
            for b in I:
                s=put('',b,*answers(label,b),index)
                if transitions is None:continue
                if transitions==packed:
                    assert cap.total()>=s,(label,cap.total(),s)
                    sk=Counter()
                    left=s
                    for target,weight in sorted(cap.items()):
                        if left==0:break
                        sk[target]=min(weight,left)
                        left-=sk[target]
                    assert left==0
                    trans=sk,ds[b]-sk
                else:trans=transitions(label,b)
                assert put('next_',b,*trans,after)==s
            rows.append(row)
        return rows,list(after)
    x,l1=emit(H,lambda h,a:base(h,a,1),enter)
    y,l2=emit(l1,stop,packed)
    z,_=emit(l2,last)
    assert len(index)==126
    return dict(k=5,layers=[x,y,z])
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    data = json.dumps(build(), sort_keys=True, separators=(',', ':'))
    sys.stdout.buffer.write(data.encode('ascii') + b'\n')
