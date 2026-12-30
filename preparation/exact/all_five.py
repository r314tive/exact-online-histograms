"""All five-letter equality profiles, without solving an optimization problem.

Pass a decimal bit mask 0..31, then zero to two disjoint pairs, e.g. 31 01 23.
Each endpoint of a pair must have its bit set. Positions 6, 7 and 8 have
126, 181 + popcount(mask) and 171 + twice the number of pairs states.
The rank of differences on equal counts is popcount(mask) minus pair count.
For uniform inputs these realize all 142 optimal terminal profiles across
the six allowed rank bounds. This is not a minimality assertion for width.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from operator import and_

import sys

def build(bits,pairs=()):
    if not __debug__: raise SystemExit('Enable assertions')
    if type(bits) is not int or bits not in range(32):
        raise ValueError('mask must be an integer from 0 to 31')
    kept={i for i in range(5) if bits & (1<<i)}
    paired={}
    for pair in pairs:
        if not (isinstance(pair,str) and len(pair)==2 and
                pair[0]<pair[1] and set(pair)<=set('01234')):
            raise ValueError('each pair must have two increasing digits from 0..4')
        j,b=map(int,pair)
        if not {j,b}<=kept or paired.keys() & {j,b}:
            raise ValueError('pairs must be disjoint subsets of the selected digits')
        paired[j]=b
        paired[b]=j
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

    def block(i,j):
        rest=[d for d in I if d!=j]
        return tuple(rest[:2] if i in rest[:2] else rest[2:])

    def base(q,b,t):
        rd=Counter({add(old(q,d),b):n for d,n in enumerate(q) if n and not(q==u and d==b)})
        return Counter({q:t+int(q==u)}),rd

    # Middle states are O(q), A(i,j), V(i,j), X(i,d), C(j,group), M, and F(j).
    # X(i,i) denotes the additional row used only with two distinct doubles.
    def enter(q,a):
        z=add(q,a)
        if q==u and a in kept:return Counter({('M',):2}), Counter({('F',a):4})
        if q==u:
            g=block((a+1)%5,a)
            rd=Counter({('C',a,g):2})
            for d in g:rd['A',d,a]+=1
            return Counter({('M',):2}),rd
        if q.count(0)==1:
            i,j=q.index(0),q.index(2)
            skip=unit(('A',i,j))
            if a==i:
                g=block(i,j)
                d=next(x for x in g if x!=i)
                if j in kept:return skip,Counter({('A',d,j):1,('C',j,g):4})
                return skip,Counter({('A',d,j):1,('C',j,g):2,('M',):2})
        else:skip=unit(('O',q))
        allstates=Counter()
        for d,n in enumerate(z):
            if not n:continue
            y=old(z,d)
            if y.count(0)>=2:allstates['O',y]+=n
            else:
                i,j=y.index(0),y.index(2)
                allstates['A',i,j]+=Q(n,2)
                allstates['V',i,j]+=Q(41*n,112)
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

    def stop(label,b):
        tag,*p=label
        if tag=='O':reservoirs=[p[0]]
        if tag=='M':reservoirs=[u]
        if tag=='F':reservoirs=[h(d,p[0]) for d in I if d!=p[0]]
        if tag=='C':
            j,g=p
            reservoirs=([u,u] if j in kept else [])+[h(d,j) for d in I if d!=j and d not in g]
        if tag in ('A','V','X'):
            i,j=p
            if tag=='X':return Counter(),unit(add(old(u,i),b))
            reservoirs=[h(i,j)]
        sk,rd=Counter(),Counter()
        for q in reservoirs:
            a,r=base(q,b,2)
            sk.update(a);rd.update(r)
        if tag=='V':
            sk=lin((8,sk));rd=lin((8,rd),(-15,unit(add(old(u,i),b))))
        return sk,rd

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

    def individualized(i,j,b):
        y=h(i,j)
        d=next(x for x in I if x!=j and x not in block(i,j))
        row=ordinary(y,b).copy()
        if b==i:
            for x in I:row.pop(U(x),None)
            row[P(old(y,d))]+=1
            row[S(u)]+=4
            for x in I:row[G(x)]=Q(1,5) if x==j else Q(16,5)
        if b==d:
            row[U(i)]-=1
            row[P(old(y,d))]+=1
        assert row.total()==56
        return row

    def shared(i,j,b):
        # g={i,p}, and the other pair is T.
        g=block(i,j)
        p=next(x for x in g if x!=i)
        T=[x for x in I if x!=j and x not in g]
        y=h(i,j)
        row=ordinary(y,b).copy()
        if b==i:
            for x in I:
                row.pop(U(x),None)
                row[G(x)]=Q(4,5) if x in (i,j) else Q(16,5)
            row[S(u)]+=4
            for t in T:
                row[S(h(t,j))]+=Q(9,10)
                row[P(old(y,t))]+=Q(1,2)
        elif b==j:
            row[P(old(y,p))]-=1
            for t in T:row[P(old(y,t))]+=Q(1,2)
        else:
            z=h(i,b)
            row[P(old(z,j))]-=2
            if b==p:
                for t in T:row[P(old(z,t))]+=1
            else:
                row[P(old(z,p))]-=1
                for t in T:row[P(old(y,t))]+=Q(1,2) if b==t else Q(5,2)
        assert row.total()==56
        return row

    def A(i,j,b):
        if j in kept:return individualized(i,j,b)
        return shared(i,j,b)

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
        if tag=='A':return norm(A(*p,b),56)
        if tag=='X':return X(*p,b)
        if tag=='V':
            i,j=p
            terms=[(-5,X(i,d,b)) for d in I if d not in (i,j)]
            return norm(lin((2,ordinary(h(i,j),b)),(-1,A(i,j,b)),*terms),41)
        if tag=='M':return norm(mask(b),56)
        if tag=='F':
            j=p[0]
            row=lin((1,full(j,b,2)),(-2,mask(b)))
            if paired.get(j)==b:
                # The observed a=j followed by b on an all-distinct start.
                # Six times the masses used in the paper. These two old
                # parts have no common skip continuation (zero at b=g).
                edge=tuple(sorted((b,j)))
                for t,g in enumerate([i for i in I if i not in edge][:2]):
                    assert row[U(g)]==12
                    row[U(g)]-=Q(8,3)
                    row['Z',(edge,t)]+=Q(8,3)
            return norm(row,224)
        if tag=='C':
            j,g=p
            if j in kept:return norm(lin((1,full(j,b,1)),*((-1,A(i,j,b)) for i in g)),224)
            return norm(lin((1,full(j,b,2)),(-2,mask(b)),*((-1,A(i,j,b)) for i in g)),112)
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
        if tag=='Z':
            edge,t=y
            outside=[i for i in I if i not in edge]
            g=outside[t ^ int(c==edge[0])]
            return Counter(),unit(add(old(u,g),c))
        if tag=='S':
            row=bundle(y)
            return unit(y),Counter({add(w,c):v for (t,w),v in row.items() if t=='P'})
        if tag=='P':return Counter(),unit(add(y,c))
        if tag=='G' or c==y:return Counter(),Counter({add(old(u,g),c):1 for g in I if g not in (c,y)})
        assert tag=='L'
        return Counter(),unit(u)

    def finish():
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
        assert (len(x),len(y),len(z))==(126,181+len(kept),171+len(paired))
        return dict(k=5,layers=[x,y,z])
    return finish()

def encode(bits,pairs=()):
    data=json.dumps(build(bits,pairs),sort_keys=True,separators=(',',':'))
    return data.encode('ascii') + b'\n'

if __name__=='__main__':
    if len(sys.argv)<2 or sys.argv[1] not in {str(n) for n in range(32)}:
        raise SystemExit('python3 -IBS all_five.py MASK [PAIR ...], decimal mask in 0..31')
    sys.stdout.buffer.write(encode(int(sys.argv[1]),sys.argv[2:]))
