"""Exact example for nonempty finite rational closed sets, B >= 9/212.

The canonical distinguished point is the first point in the supplied list.
An omitted list means the entire simplex with q* equal to e1 unless --star is set.
The response is affine in p. The optional polynomial mode is intended for small B
and short finite sets, since the degree and the bit sizes can grow very quickly.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,json,gzip,runpy,sys,argparse
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from math import prod, ceil
from contextlib import redirect_stdout
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
c=runpy.run_path(str(Path(__file__).with_name('complete.py')))
sec=c['sec']
rad=c['s']['rad']
Y=tuple(combinations_with_replacement(range(5),5))
A=range(5)
J=range(4)
M=(Q(53,3),Q(27),Q(27),Q(27))
E=(167,172,177,182)
B0=Q(9,212)
r0=Q(1,36)
def unit(i):return tuple(Q(k==i)for k in J)
def checkpt(a):return len(a)==4 and min(a)>=0 and sum(a)==1
def position(*s):return str(Y.index(tuple(sorted(s))))
def load():
    raw=gzip.decompress((U/'confined188/cap.json.gz').read_bytes())
    return json.loads(raw,object_pairs_hook=c['field']['unique'])
def vector(i):return {E[i]:1/M[i],E[i]+1:-Q(1,45)}
def build():
    x,y=Counter(),Counter()
    for i,sign in ((2,1),(3,-1)):
        for l,v in vector(i).items():
            for a in A:
                x[l,a,position(0,0,0,1,a)]+=sign*27*v
                x[l,a,position(0,0,0,2,a)]-=sign*27*v
    for i,j,t,b in ((0,3,3,2),(1,2,4,1)):
        for k,sign in ((i,1),(j,-1)):
            for l,v in vector(k).items():
                y[l,-1,position(0,0,0,t,b)]-=sign*v
                for a in A:
                    y[l,a,position(0,0,0,t,a)]+=sign*v
    return dict(x),dict(y)
X,Yd=build()
def around(i,j,a,b,scale=Q(1)):
    r=Counter()
    for k,sign in ((i,1),(j,-1)):
        for l,v in vector(k).items():
            for c0 in A:
                r[l,c0,position(0,0,0,a,c0)]+=sign*scale*v
                r[l,c0,position(0,0,0,b,c0)]-=sign*scale*v
    return r
R=around(0,1,3,4)
Y0=around(1,2,1,4)
Y0.update(around(2,3,1,2))
Y0={j:v for j,v in Y0.items()if v}
assert X==around(2,3,1,2,Q(27))
doc,axes=load()
base=c['field']['apply'](doc,axes,0)
def square(q,o):
    return sum((x-y)**2 for x,y in zip(q,o,strict=True))
def gate(q,C,k=1):
    if C is None:return Q()
    assert C and k>=1
    g=prod(square(q,o)/4 for o in C)/len(C)
    return g**k/k
def cutoff(B):return max(22,ceil(3125*(B-r0)**2))
def factor(B,x2,poly):
    if poly:return (1-x2/5)**cutoff(B)
    return 1/(1+(1+625*(B-r0)**2)*x2)
def values(p,q,B,C,k=1,star=None,poly=False):
    assert checkpt(p) and checkpt(q) and B>=B0 and k>=1
    if star is None:star=unit(0) if C is None else C[0]
    assert checkpt(star) and (C is None or (star in C and all(checkpt(o)for o in C)))
    x=q[2]-star[2]
    h=(B-r0)*x*factor(B,square(q,star)+3*x*x,poly)if B>B0 else Q()
    eps=min(Q(1,1000),B-B0)if B>B0 else Q(1,1000)
    g=gate(q,C,k)
    z=eps*p[1]*g**3/4
    assert abs(h)<=Q(1,100) and 0<=z<=eps/4
    return h,z
def patch(p,q,directions):
    obj=base(p,q)
    for delta,r in directions:
        if not r:continue
        for (i,a,y),v in delta.items():
            label=obj['layers'][2][i]
            row=label['skip']if a==-1 else label['read'][a]
            w=Q(row[y])+v*r
            assert 0<w<1
            row[y]=str(w)
    return obj
def make(p,q,B,C,k=1,star=None,poly=False):
    h,z=values(p,q,B,C,k,star,poly)
    return patch(p,q,((X,h),(Yd if B>B0 else Y0,z)))
def law(r,a):
    d=Counter()
    for data in (r['skip'],r['read'][a]):
        d.update({k:Q(x)for k,x in data.items()})
    assert sum(d.values())==1 and min(d.values())>0
    return d
def tv(p,q):return sum(abs(x-y)for x,y in zip(p,q,strict=True))/2
def radius(u,v):return sum((u-v).values())
def use(row,a):
    t=Counter()
    for data in row['next_skip'],row['next_read'][a]:
        t.update({int(i):Q(x)for i,x in data.items()})
    assert sum(t.values())==1
    return t
def prove():
    first,mid,last=doc['layers']
    assert c['early'](doc)
    assert len(X)==40 and len(Yd)==48 and len(Y0)==60 and len(R)==40
    assert not X.keys()&Yd.keys()
    truth=set(E)|{i+1 for i in E}
    assert {i for i,*_ in Yd}==truth
    assert {i for i,*_ in Y0}==truth-{167,168}
    assert {i for i,*_ in R}==truth-{177,178,182,183}
    assert max(map(abs,Y0.values()))==Q(1,27) and max(map(abs,R.values()))==Q(3,53)
    tab={(i,a,str(y)):tuple(map(Q,v)) for _,i,a,y,*v in axes}
    assert len(tab)==len(axes)
    for (i,a,y) in X.keys()|Yd.keys()|R.keys()|Y0.keys():
        lab=last[i]
        co=tab.get((i,a,y),(Q(),)*8)
        row=lab['skip']if a==-1 else lab['read'][a]
        assert Q(row[y])+min(co[:4])+min(co[4:])>=(Q(4,135)if a==-1 else Q(1,18))
    assert max(map(abs,X.values()))==1
    assert max(map(abs,Yd.values()))==Q(3,53)
    for i in truth:
        assert any((i,0,position(0,0,0,0,t)) in Yd and (i,0,position(0,0,0,0,t))not in X for t in (3,4))
    n=0
    common=Counter()
    columns={(l,a):use(row,a)for l,row in enumerate(mid)for a in A}
    for row in first:
        for a in A:
            mu=use(row,a)
            for b in A:
                m=Counter()
                for j,r in mu.items():
                    for i,x in columns[j,b].items():
                        if i in truth:m[i]+=r*x
                vals={sum(v*m[l]for l,v in vector(i).items())for i in J}
                assert len(vals)==1,(m,n,b)
                common[vals.pop()]+=1
                n+=1
    assert n==3150 and common=={Q():3145,Q(1,504):5}
    print('PASS smooth coefficients',len(X),len(Yd),'equalities',n)
    return True
def metrics():
    vertices=tuple(unit(i) for i in J)
    values={(i,j):base(p,q)['layers'][2]for i,p in enumerate(vertices)for j,q in enumerate(vertices)}
    P,Qa=Counter(),Counter()
    for i,j in permutations(J,2):
        for k in J:
            P|=Counter(c['s']['distance'](values[i,k],values[j,k]))
            Qa|=Counter(c['s']['distance'](values[k,i],values[k,j]))
    assert set(Qa)==set(E)|{i+1 for i in E} and len(P)==14 and set(P)&set(Qa)=={168}
    assert [Qa[i]for i in E]==[B0,r0,r0,r0] and all(Qa[i+1]==Q(1,60)for i in E)
    assert max(P.values())==Q(1,7) and P[168]==Q(7,270)
    d=law(values[0,2][177],2)
    a=law(values[0,0][177],2)
    one=position(0,0,0,1,2)
    two=position(0,0,0,2,2)
    assert d[one]>=a[one] and d[two]<=a[two] and radius(d,a)==r0
    z=position(0,0,0,2,4)
    assert abs(law(values[0,0][168],0)[z]-law(values[2,0][168],0)[z])==Q(2,135)
    for i in Qa:
        y=position(0,0,0,0,4 if i in (177,178)else 3)
        assert law(values[0,0][i],0)[y]!=law(values[0,2][i],0)[y]
        assert not X.get((i,0,y))
    idx=170
    assert P[idx]==Q(1,7) and idx not in Qa
    print('PASS smooth slopes at source',P[idx],Qa[167],Qa[177],P[168],Qa[168])
    return set(P),set(Qa)
def chord(star,i,u):
    return tuple((1-u)*a+u*v for a,v in zip(star,unit(i),strict=True))
def exercise(full=False):
    prove()
    P,Qa=metrics()
    C0=(unit(1),unit(3))
    C1=((Q(1,3),Q(),Q(2,3),Q()),)
    bar=(Q(1,4),)*4
    sym=(Q(0),Q(1,2),Q(1,2),Q(0))
    total=0
    C2=(bar,unit(0),unit(3))
    cfg=[(B0,C2,1,False),(B0+Q(1,10**18),C0,1,False),(Q(1,16),C0,4,False),
         (Q(1,7),C1,1,False),(Q(9),C1,2,False),(Q(10**30),C0,1,False),
         (Q(1,5),None,1,False),(Q(1,7),C1,2,True),(Q(1,16),C2,1,True)]
    for B,C,k,poly in cfg:
        star=C[0] if C else sym
        def read(p,q):
            nonlocal total
            obj=make(p,q,B,C,k,star,poly)
            if full:assert rad['verify'](sec['normalize'](obj),p,q,188,0)
            total+=1
            return obj['layers'][2]
        ref={}
        for q in dict.fromkeys((star,sym,bar,*(C or ()),unit(0))):
            r=read(bar,q)
            v=[read(unit(i),q)for i in J]
            changed=set().union(*(c['s']['distance'](r,y)for y in v))
            val=gate(q,C,k)
            assert (val==0)==(C is None or q in C)
            assert changed==(P if not val else P|(Qa if B>B0 else Qa-{167}))
            if val:
                assert set(c['s']['distance'](v[0],v[1]))>=changed-P
            assert max(max(c['s']['distance'](v[i],v[j]).values())for i,j in permutations(J,2))==Q(1,7)
            if not val:
                for p in (bar,*map(unit,J)):
                    assert make(p,q,B,C,k,star,poly)==make(p,q,B,None,k,star,poly)
            if C and q in C and q[2]!=star[2] and B>B0:
                assert make(bar,q,B,C,k,star,poly)!=base(bar,q)
            ref.update({(p,q):z for p,z in zip([bar,*map(unit,J)],[r,*v],strict=True)})
        scale=1+int(B)
        last=r0
        for u in (()if B==B0 else (Q(1,100*scale),Q(1,10**7*scale))):
            left=chord(star,0,u)
            right=chord(star,2,u)
            a=law(read(unit(0),left)[177],2)
            d=law(read(unit(0),right)[177],2)
            estimate=radius(d,a)/u
            alpha=B-r0
            def ratio(i):
                w=unit(i)
                return factor(B,u*u*(square(star,w)+3*(star[2]-w[2])**2),poly)
            expected=r0+alpha*(star[2]*ratio(0)+(1-star[2])*ratio(2))
            assert last<estimate==expected<=B
            last=estimate
        if B>B0:assert last>=B*(1-Q(1,10**9))
        else:assert max(c['s']['distance'](ref[unit(0),star],ref[unit(0),unit(0)]).values())<=B
        for (p,q),(p1,q1)in permutations(ref,2):
            dp,dq=tv(p,p1),tv(q,q1)
            if dp and dq and (p!=bar or q1!=bar):continue
            laws=c['s']['distance'](ref[p,q],ref[p1,q1])
            val=max(laws.values(),default=Q())
            assert val<=max(dp,dq)*max(B,Q(1,7))
            if not dp:assert val<=dq*B
            if not dq:assert val<=dp*Q(1,7)
        print('PASS smooth cap',B,'gate degree',6*(len(C)if C else 0)*k,'price outside',(21 if B>B0 else 20)if C else 14,
              'polynomial',poly,'distinct q',len(ref)//5,flush=True)
    assert total==222
    print('PASS smooth instances',total,'decoded',total if full else 0)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true')
    mode.add_argument('--emit',nargs=3,metavar=('B','P','Q'))
    parser.add_argument('--point',action='append',type=sec['vector'],help='a zero of the gate, may be repeated')
    parser.add_argument('--power',type=int,default=1)
    parser.add_argument('--star',type=sec['vector'],help='designated point, must belong to the zero set')
    parser.add_argument('--poly',action='store_true',help='use polynomial h, intended for small B')
    args=parser.parse_args()
    if not args.emit:
        if args.point or args.power!=1 or args.star or args.poly:parser.error('expected --emit')
        exercise(args.all)
        return
    b,p,q=args.emit
    try:
        B=Q(b)
        if B<B0 or args.power<1:raise ValueError('require B >= 9/212 and positive power')
        p,q=map(sec['vector'],(p,q))
        C=tuple(dict.fromkeys(args.point))if args.point else None
        if args.star and C and args.star not in C:raise ValueError('designated point outside the set')
        obj=make(p,q,B,C,args.power,args.star,args.poly)
        raw=sec['normalize'](obj)
        with redirect_stdout(sys.stderr):
            assert c['early'](obj) and rad['verify'](raw,p,q,188,0)
            print('PASS smooth price',14 if not gate(q,C,args.power)else (21 if B>B0 else 20),'Lp Lq L',Q(1,7),B,max(B,Q(1,7)))
        sys.stdout.buffer.write(raw)
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
if __name__=='__main__':main()
