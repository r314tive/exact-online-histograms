"""Check three disjoint history exchanges. Every capacity bound is exact or rounded down."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import exchange as e
from itertools import product,combinations
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
from collections import Counter
import json
HERE=Path(__file__).parent
def init():
    e.obj,e.b,e.multiplicities,e.child,e.Y_INDEX,e.active,e.vectors,e.counts,e.add,e.A,e.BYTE,e.S=e.load()
    e.U=e.obj.unit
    global Y,S,t,R,K,slots,names
    Y=bytes([5,0,0,0,0]);S=e.S;t=bytes([3,0,0,0,0])
    R=bytes([0]); K=bytes([S])
    names=('w','s','r','ss','sr','rs','rr','as0','as1','a00','a01','aa0','aa1','ab0','ab1')
    slots=[]
    # r,s refer to reading and skipping 14 after skipping 13.
    # After reading a nonzero a, at 15 retain either zero or one copy of it.
    def out(a=0,b=0):return e.add(e.add(t,a),b)
    def slot(key,h,y):
        slots.append((names.index(key),h,y))
    slot('w',K,Y)
    slot('s',K+K,Y)
    slot('ss',K+K+K,Y)
    slot('rs',K+R+K,Y)
    for a in e.A:
        A=e.BYTE[a]
        slot('r',K+A,out(a))
        slot('sr',K+K+A,out(a))
        slot('rr',K+R+A,out(a))
        if a==0:continue
        slot('as0',K+A+K,Y)
        slot('as1',K+A+K,out(a))
        for b in e.A:
            j='a0' if b==0 else ('aa' if b==a else 'ab')
            slot(j+'0',K+A+e.BYTE[b],out(b))
            slot(j+'1',K+A+e.BYTE[b],out(a,b))
    assert len(set((h,y) for _,h,y in slots))==len(slots)==67

def legal(r):
    w,s,t,ss,sr,rs,rr,b,c,a0,a1,d0,d1,e0,e1=r
    return (min(r)>=0 and w==s+t and s==ss+sr and t==rs+rr and
            t-b-c==a0+a1==d0+d1==e0+e1)

@lru_cache(None)
def contribution(g):
    hits=[]
    for j,(_,h,y) in enumerate(slots):
        key=g,h
        if key in e.b.Q:
            table,_,inverse=e.b.Q[key]
            v=table.get(inverse[e.Y_INDEX[y]],0)
            if v:hits.append((j,v))
    return hits

def lower(seq,units):
    """Integer floor on each nonnegative term of the seven-letter read path."""
    p={bytes(5):units}
    u=bytes(5)
    for a in seq:
        trans=e.edges(u,a)
        val=e.level(u)[1]
        q=Counter()
        for g,y in p.items():
            assert val[g]>0
            for r,n in trans[g,a].items():
                s=y*n//val[g]
                if s:q[r]+=s
        u=e.add(u,a)
        p=q
    mult,mass=e.level(u)
    z=[0]*len(slots)
    for g,y in p.items():
        w=(y*mult[g]*e.U)//mass[g]
        for j,v in contribution(g):
            z[j]+=v*w
    amount=[units]*len(names)
    for (i,h,y),v in zip(slots,z):
        amount[i]=min(amount[i],v//e.U)
    return amount

def neighbours(J,units):
    row=[units]*len(names)
    count=0
    for v in product(range(1,5),repeat=len(J)):
        seq=bytearray(7)
        for k,a in zip(J,v):seq[k-6]=a
        row=list(map(min,row,lower(bytes(seq),units)))
        count+=1
    assert count==4**len(J)
    return row

def coords(J):
    return ''.join(str(i-6) for i in J)
def parts(V):
    return tuple(int(k)+6 for k in V)
def terms():
    base=bytes(7)
    c=e.coefficient(base)
    f12=e.marginal(c,b'')
    f13=e.marginal(c,R)
    f14=e.marginal(c,R+R)
    last=e.marginal(c,R+R+K,Y)
    assert e.marginal(c,K)==f12-f13 and e.marginal(c,R+K)==f13-f14
    assert e.marginal(c,R+K,Y)==f13-f14
    assert e.marginal(c,R+R+K)==last
    row=[None]*len(names)
    for i,h,y in slots:
        a=e.marginal(c,h,y)
        if row[i] is None:row[i]=a
        else:assert row[i]==a
    assert legal(row) and row[0]==f12-f13
    end=e.marginal(c,R+K+K,Y)
    assert 0<end<f13-f14
    zero=bytes([4,0,0,0,0])
    for a in e.A:
        assert e.marginal(c,R+K+e.BYTE[a],e.add(zero,a))==f13-f14-end
    return (f14-last,f13-f14,f12-f13),row,end,last,f12

def supplies():
    zero=bytes(7)
    return {coords(J):e.marginal(e.coefficient(zero,J),R+R+K,Y)
            for n in range(1,5) for J in combinations(range(6,13),n)}

def limit15():
    # A fully informed terminal row suffices for every nonzero neighbour.
    # For 0^14 the full *actual* history is used, including earlier forgetting.
    zero=bytes([4,0,0,0,0])
    cap=[Q(1)]*5
    count=0
    for u in e.vectors(7):
        if not 3<=u[0]<7:continue
        support=list(e.active((u,R+R)))
        for a in e.A:
            y=e.add(zero,a)
            rem=Q(comb(u[0]+7,4),3003)-sum(mult*e.entry(v,h+e.BYTE[a],y)
                                                    for (v,h),mult in support)
            cap[7-u[0]]=min(cap[7-u[0]],rem)
            count+=1
    assert count==345 and min(cap)>0
    return cap

def limit14(J):
    """Lower capacities for skip14, skip14+skip15 and skip14+read15."""
    zero=bytes([4,0,0,0,0])
    lim=[Q(1)]*3
    for vals in product(range(1,5),repeat=len(J)):
        seq=bytearray(7)
        for k,a in zip(J,vals):seq[k-6]=a
        c=e.coefficient(bytes(seq))
        val=[e.marginal(c,R+K,Y),e.marginal(c,R+K+K,Y),
             min(e.marginal(c,R+K+e.BYTE[a],e.add(zero,a)) for a in e.A)]
        lim=list(map(min,lim,val))
    return lim

def read_plan():
    info=json.loads((HERE/'simpleplan4.json').read_text())
    d=info['d']
    plans=info['plan']
    assert d==500 and len(plans)==3
    for p,r in zip(plans,(4,2,4)):
        assert sum(p.values())==d
        for key,u in p.items():
            assert 0<len(key)<=r and key==''.join(sorted(set(key))) and set(key)<=set('0123456')
            assert type(u) is int and u>0
    return plans,d

def check(plans,d,W,free,U,early,cap15,cap14,cap13):
    # All three weights for a mask are carved from disjoint pieces of the
    # same all-zero path ending in two reads, then a skip.
    assert sum(map(len,plans))>0
    margins=[[],[],[],[]]
    count=0
    for k,v in free.items():
        spent=sum(w*p.get(k,0) for w,p in zip(W,plans))/d
        assert spent<=v,('joint supply',k)
        if spent:margins[0].append(v-spent)
        fractions=[Q(sum(w for j,w in p.items() if set(k)<=set(j)),d) for p in plans]
        a,b,c=fractions
        margins[1].append(cap15[len(k)]-a*W[0])
        if len(k)<=2:
            margins[2].extend(limit-b*z for limit,z in zip(cap14[k],[W[1],early,W[1]-early]))
        else:
            assert b==0
        margins[3].extend(limit-c*z for limit,z in zip(cap13[k],U))
        count+=4**len(k)
    assert count==11564 and len(free)==98
    for m in margins:assert min(m)>=0
    return [min(m) for m in margins]

def main():
    import contextlib,io
    # The decoder subprocess writes its own timing to standard error.
    with contextlib.redirect_stdout(io.StringIO()),contextlib.redirect_stderr(io.StringIO()):
        init()
    plans,d=read_plan()
    W,row,early,last,f12=terms()
    free=supplies()
    cap15=limit15()
    cap14={k:limit14(parts(k)) for k in free if len(k)<=2}
    units=10**18
    cap13={k:[Q(v,units) for v in neighbours(parts(k),units)] for k in free}
    margins=check(plans,d,W,free,row,early,cap15,cap14,cap13)
    assert last+sum(W)==f12 and Q(57275,10**6)<f12<Q(57276,10**6)
    print('PASS EF 50000, 98 masks, 345 final-word prices, 364 neighbours at 14 and 11564 at 13')
    print('PASS 67 continuation entries, three disjoint exchanges, mask counts',list(map(len,plans)))
    print('min slack in units of 10^-12 (down)',[int(x*10**12) for x in margins])
    print('price radius',f12)
    print('PASS exact 0.057275 < F12 < 0.057276')
    trial=[p.copy() for p in plans]
    trial[0]={'0':d}
    try:check(trial,d,W,free,row,early,cap15,cap14,cap13)
    except AssertionError:print('REJECT assigning entire first budget to one mask')
    else:raise ArithmeticError('mutation accepted')

if __name__=='__main__':
    if not __debug__ or len(sys.argv)>2 or sys.version_info<(3,11):
        raise SystemExit('Use python3 -IBS transport.py [EF-archive]')
    main()
