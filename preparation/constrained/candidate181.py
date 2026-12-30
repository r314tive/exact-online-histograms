"""Five-letter public-clock witness. Standard library only, no solver or input tables."""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from operator import and_

I=range(5)
u=(1,)*5
def add(q,i,n=1):return q[:i]+(q[i]+n,)+q[i+1:]
def old(q,d):return add(q,d,-1)
def h(i,j):return add(old(u,i),j)
def allhist(n):return [tuple(w.count(i) for i in I) for w in combinations_with_replacement(I,n)]
H,W=allhist(5),allhist(4)
S=lambda y: ('S',y)
P=lambda w: ('P',w)
U=lambda i: P(old(u,i))
G=lambda v: ('G',v)
L=lambda v: ('L',v)
unit=lambda x:Counter({x:1})
B=Counter({G(i):Q(4,5) for i in I})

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

# One-hole skip packet contains 55 A plus one Delta = X(i,i).
def packet(i,j):
    return Counter({('A',i,j):Q(55,56),('X',i,i):Q(1,56)})

def enter(q,a):
    z=add(q,a)
    if q==u:return Counter({('M',):2}), Counter({('F',a):4})
    if q.count(0)==1:
        i,j=q.index(0),q.index(2)
        skip=packet(i,j)
        if a==i:
            rd=Counter({('C',j):2})
            for t in I:
                if t not in (i,j):rd.update(packet(t,j))
            return skip,rd
    else:skip=unit(('O',q))
    allstates=Counter()
    for d,n in enumerate(z):
        if not n:continue
        y=old(z,d)
        if y.count(0)>=2:allstates['O',y]+=n
        else:
            i,j=y.index(0),y.index(2)
            allstates['A',i,j]+=Q(55*n,112)
            allstates['V',i,j]+=Q(124*n,336)
            allstates['X',i,i]+=Q(2*n,336)
    if z.count(0)==1:
        i=z.index(0)
        if 3 in z:
            for d in I:
                if d not in (i,z.index(3)):allstates['X',i,d]+=Q(15,112)
        else:
            for d in I:
                if z[d]==1:allstates['X',i,d]+=Q(5,56)
            allstates['X',i,i]+=Q(20,56)
    allstates.subtract(skip)
    assert min(allstates.values())>=0 and allstates.total()==5
    return skip,+allstates

def stopPacket(i,j,b):
    y=h(i,j)
    rd=Counter({h(i,b):(16 if b==i else 17 if b==j else Q(52,3))})
    for d in I:
        if d in (i,j):continue
        rd[add(old(y,d),b)]=8+Q((b==i)-(b==d),3)
    return Counter({y:15}), rd

def stop(label,b):
    tag,*p=label
    if tag=='O':return base(p[0],b,2)
    if tag=='M':return base(u,b,2)
    if tag=='X':return Counter(),unit(h(p[0],b))
    if tag=='C':
        j=p[0]
        sk=Counter({u:48})
        for i in I:
            if i!=j:sk[h(i,j)]+=1
        rd=Counter({h(i,b):(16 if i==j else 15 if b==j else Q(44,3)) for i in I if i!=b})
        return sk,rd
    if tag=='F':
        sk,rd=Counter(),Counter()
        for d in I:
            if d==p[0]:continue
            s,r=base(h(d,p[0]),b,2)
            sk.update(s);rd.update(r)
        return sk,rd
    i,j=p
    sk,rd=stopPacket(i,j,b)
    if tag=='A':return sk,lin((1,rd),(-1,unit(h(i,b))))
    assert tag=='V'
    s,r=base(h(i,j),b,2)
    return lin((16,s),(-1,sk)),lin((16,r),(-1,rd),(-Q(44,3),unit(h(i,b))))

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

def A(i,j,b):
    # Continuation of the complete packet in 56 units.
    y=h(i,j)
    row=ordinary(y,b).copy()
    if b==i:
        for x in I:row.pop(U(x),None)
        row[S(u)]+=4
        for x in I:
            row[G(x)]=Q(4,5) if x==j else Q(16,5)
            if x not in (i,j):row[S(h(x,j))]+=Q(2,15)
    elif b!=j:
        row[S(y)]-=Q(2,15)
        row[U(i)]+=Q(2,15)
    assert row.total()==56
    return row

def X(i,d,b):
    if b==i:return norm(unit(S(u))+B if d==i else Counter({U(i):1,U(d):4}),5)
    y=h(i,b)
    return norm(Counter({U(i):6,S(y):6})+Counter({P(old(y,t)):1 for t in I if t not in (i,b)}),15)

def mask(b):
    out=lin((12,unit(S(u))),(3,B),(2,unit(G(b))))
    for d in I:
        if d!=b:out[S(h(d,b))]+=3
    for d,e in combinations([x for x in I if x!=b],2):out[P(old(h(d,b),e))]+=3
    return out

def full(j,b,m):
    z=add(add(u,j),b)
    count=lambda y:prod(comb(x,n) for x,n in zip(z,y))
    F=1 if b==j else 2
    raw=Counter({S(y):6*count(y) for y in H})
    raw[S(u)]+=6*F
    raw.update({P(w):6*(count(w)-F*int(max(w)==1)) for w in W})
    raw.update(lin((6*F,B)))
    if b==j:
        for t in I:
            if t!=j:raw[U(t)]-=Q(4*m,3)
        raw[G(j)]+=4*m
        raw[L(j)]+=Q(4*m,3)
    return +raw

def destination(label,b):
    tag,*p=label
    if tag=='O':return norm(ordinary(p[0],b),56)
    if tag=='A':return norm(lin((1,A(*p,b)),(-1,X(p[0],p[0],b))),55)
    if tag=='X':return X(*p,b)
    if tag=='V':
        i,j=p
        terms=[(-5,X(i,d,b)) for d in I if d not in (i,j)]
        return norm(lin((2,ordinary(h(i,j),b)),(-1,A(i,j,b)),(Q(1,3),X(i,i,b)),*terms),Q(124,3))
    if tag=='M':return norm(mask(b),56)
    if tag=='F':return norm(lin((1,full(p[0],b,2)),(-2,mask(b))),224)
    if tag=='C':
        j,=p
        return norm(lin((1,full(j,b,1)),*((-1,A(i,j,b)) for i in I if i!=j)),112)
    raise ValueError(label)

# Absorb the 35 prepared rows with support at most two into the skip rows.
@cache
def bundle(y):
    return unit(S(y))+Counter({P(old(y,d)):Q(n,3) for d,n in enumerate(y)
                                 if n and old(y,d).count(0)>=3})

def packed(label,b):
    row=destination(label,b)
    new=Counter()
    for (tag,y),w in row.items():
        if tag=='P' and y.count(0)>=3:continue
        new[tag,y]=w*(bundle(y).total() if tag=='S' else 1)
    assert lin(*((w,norm(bundle(y)) if t=='S' else unit((t,y))) for (t,y),w in new.items()))==row
    return norm(new,1)

def last(label,c):
    tag,y=label
    if tag=='S':
        row=bundle(y)
        return unit(y),Counter({add(w,c):v for (t,w),v in row.items() if t=='P'})
    if tag=='P':return Counter(),unit(add(y,c))
    if tag=='G' or c==y:return Counter(),Counter({add(old(u,g),c):1 for g in I if g not in (c,y)})
    assert tag=='L'
    return Counter(),unit(u)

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
    print(json.dumps(build(),sort_keys=True,separators=(',',':')))
