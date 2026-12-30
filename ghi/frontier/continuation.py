"""Check a four-stage exchange and a common continuation using exact arithmetic."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import transport as t
from transport import e,product,Q,combinations,Counter,comb,json,HERE,lru_cache
unit=10**18
def labelled(n,keys):
    for v in product(range(1,5),repeat=len(keys)):
        seq=bytearray(n)
        for k,a in zip(keys,v):seq[int(k)]=a
        yield bytes(seq)

def capacity12(seq):
    # The answer Y0 on an actual all-read prefix followed by a first skip.
    # Its unconditional optimal skip mass is C(5+u[0],5)/C(12,5).
    true=e.counts(seq)
    u=seq.count(0)+5
    m,d=e.level(true)
    y=e.Y_INDEX[t.Y]
    tab={}
    left=comb(u,5)*e.U//comb(12,5)
    assert comb(u,5)*e.U%comb(12,5)==0
    for g,v in m.items():
        if true!=g:
            tab[g]=v*e.b.early.get(((6,g),e.S),{}).get(y,0)
            left-=tab[g]
    assert left>=0
    tab[true]=left
    _,p=e.actual(seq)
    return sum(v*tab[g]/d[g] for g,v in p.items())

def open12():
    home=capacity12(bytes(6))
    u,y=e.actual(bytes(6)+t.K)
    assert sum(y.values())==home
    c=e.multiplier(u,y)
    assert home==e.marginal(c,b'')
    rows=[]
    for n in range(1,4):
        for h in map(bytes,product(range(6),repeat=n)):
            yset=[]
            for g in c:
                if (g,h) in e.b.Q:
                    tb,direct,inverse=e.b.Q[g,h]
                    yset.extend(direct[i] for i in tb)
            vals={}
            for y_i in set(yset):
                yy=e.vectors(5)[y_i]
                v=e.marginal(c,h,yy)
                if v:
                    rows.append((h,yy,v))
                    vals[yy]=v
            assert sum(vals.values())==e.marginal(c,h),(h,vals,e.marginal(c,h))
    return home,rows

def draw(seq):
    p={bytes(5):unit}
    u=bytes(5)
    for act in seq:
        v=act if act!=e.S else 0
        transfer=e.edges(u,v)
        _,mass=e.level(u)
        q=Counter()
        for g,y in p.items():
            assert mass[g]>0
            for r,n in transfer[g,act].items():
                amt=y*n//mass[g]
                if amt:q[r]+=amt
        u=e.add(u,v)
        p=q
    mult,mass=e.level(u)
    return {g:(y*mult[g]*e.U)//mass[g] for g,y in p.items()}

def requests(plan,W,d):
    events=Counter()
    for k,v in plan.items():
        for i in range(len(k)+1):
            for h in combinations(k,i):
                events[''.join(h)]+=v
    assert events['']==d
    return {k:Q(m,d)*W for k,m in events.items()}

def continuation(weight):
    """The root is skip 12. Leaves are stopped answers after steps 13 to 15."""
    home,rows=open12()
    assert len(rows)==642 and 0<weight['']<home
    @lru_cache(None)
    def hits(g):
        vals=[]
        for j,(h,y,v) in enumerate(rows):
            if (g,h) in e.b.Q:
                table,_,inv=e.b.Q[g,h]
                d=table.get(inv[e.Y_INDEX[y]],0)
                if d:vals.append((j,d))
        return vals
    # Divide each owner's available table by the total mass it must give up.
    # Take minima over all simultaneous requests. Rounding is one-sided.
    root=None
    ceiling=[None]*len(rows)
    counter=0
    for keys,ask in weight.items():
        cap0=unit
        mins=[unit*e.U]*len(rows)
        for seq in labelled(6,keys):
            cap0=min(cap0,int(capacity12(seq)*unit))
            busy=[0]*len(rows)
            for g,q in draw(seq+t.K).items():
                for j,v in hits(g):busy[j]+=q*v
            mins=list(map(min,mins,busy))
            counter+=1
        limit=Q(cap0,unit)/ask
        root=limit if root is None else min(root,limit)
        for j,v in enumerate(mins):
            x=Q(v//e.U,unit)/ask
            ceiling[j]=x if ceiling[j] is None else min(ceiling[j],x)
    # Backward recursion. At most the smaller of the stopped mass and
    # the sum of the skip capacity and the weakest read capacity.
    cap=Counter()
    cap[b'']=root
    coeffs={}
    for (h,y,_),v in zip(rows,ceiling):
        assert v>=0 and y not in coeffs.setdefault(h,{})
        coeffs[h][y]=v
        cap[h]+=v
    for n in (2,1,0):
        for h in map(bytes,product(range(6),repeat=n)):
            cap[h]=min(cap[h],cap[h+t.K]+min(cap[h+e.BYTE[a]] for a in e.A))
    assert cap[b'']>=Q(100025,100000)
    # Build one normalized subtable explicitly, with a single distribution
    # used in every compatible full history. No future letter is consulted.
    paid={b'':Q(1)}
    checked=0
    for n in range(4):
        for h in map(bytes,product(range(6),repeat=n)):
            mass=paid[h]
            assert 0<=mass<=cap[h]
            if n:
                residual=mass
                for y,price in sorted(coeffs.get(h,{}).items()):
                    give=min(price,residual)
                    assert 0<=give<=price
                    residual-=give
                    checked+=1
                assert not residual
            if n<3:
                skip=min(mass,cap[h+t.K])
                paid[h+t.K]=skip
                for a in e.A:paid[h+e.BYTE[a]]=mass-skip
    assert checked==642 and len(paid)==259
    print('PASS 12 common continuation',counter,'full prefixes,',checked,'answer cells,',
          len(paid),'histories, floor of 10^9 times capacity',int(cap[b'']*10**9))

@lru_cache(None)
def informed(d,p,q):
    # The last two letters of the prefix can now differ from zero too.
    # Test every labelled histogram and every relevant observed pair.
    zero=bytes([4,0,0,0,0])
    low=Q(1)
    count=0
    for u in e.vectors(7):
        if 7-u[0]!=d:continue
        for b,c in product(range(1,5) if p else (0,),range(1,5) if q else (0,)):
            support=list(e.active((u,bytes([b,c]))))
            for a in e.A:
                y=e.add(zero,a)
                rem=Q(comb(14-d-p-q,4),3003)-sum(m*e.entry(v,h+e.BYTE[a],y)
                                                     for (v,h),m in support)
                low=min(low,rem)
                count+=1
    assert count>0 and low>=0
    return low,count

def donors(key):
    J=t.parts(key)
    prefix=bytes(e.S if i in J else 0 for i in range(6,13))
    suffix=bytes(e.S if i in J else 0 for i in (13,14))+t.K
    return e.marginal(e.multiplier(*e.actual(prefix)),suffix,t.Y)

def stages(amount,W,row,early):
    gaps=[]
    # 15. Use the complete true state only for neighbours. At the target,
    # use all histories that actually read 1..14, including forgotten reads.
    cases=set()
    for k,ask in amount[0].items():
        if k:
            group=sum(s<'7' for s in k),int('7' in k),int('8' in k)
            low,_=informed(*group)
            cases.add(group)
            gaps.append(low-ask)
    print('PASS 15 informed prices',sum(informed(*g)[1] for g in cases),'tests')
    # 14. Exchange proportional copies of the original skip-14 continuation.
    zero=bytes([4,0,0,0,0])
    count=0
    for k,ask in amount[1].items():
        for seq in labelled(8,k):
            c=e.coefficient(seq[:7])
            h=seq[7:]+t.K
            gaps.append(e.marginal(c,h,t.Y)-ask)
            gaps.append(e.marginal(c,h+t.K,t.Y)-ask*early/W[1])
            for a in e.A:
                gaps.append(e.marginal(c,h+e.BYTE[a],e.add(zero,a))-ask*(1-early/W[1]))
            count+=1
    print('PASS 14 proportional continuation',count,'prefixes and 7 cells per prefix')
    # 13. All 67 nonzero cells of the target table, including their balances.
    count=1
    for k,ask in amount[2].items():
        if k:
            lows=t.neighbours(t.parts(k),unit)
            gaps.extend(Q(v,unit)-ask*cost/W[2] for v,cost in zip(lows,row))
            count+=4**len(k)
    print('PASS 13 proportional continuation',count,'prefixes and 67 cells per prefix')
    assert min(gaps)>=0
    continuation(amount[3])

def weight(plans,d,W):
    assert len(plans)==4 and type(d) is int and d>0
    for i,plan in enumerate(plans):
        assert sum(plan.values())==d
        for k,m in plan.items():
            assert 0<len(k)<=(2 if i==1 else 4) and k==''.join(sorted(set(k)))
            assert k[0]<'6' and set(k)<=set('012345678'[:9-i])
            assert type(m) is int and m>0
    gaps=[]
    for k in sorted(set().union(*plans)):
        gaps.append(donors(k)-sum(p.get(k,0)*w/d for p,w in zip(plans,W)))
    assert min(gaps)>=0
    print('PASS shared supplies',len(gaps),'masks, floor of 10^12 times min slack',int(min(gaps)*10**12))
    return [requests(p,w,d) for p,w in zip(plans,W)]

def main():
    import contextlib,io
    with contextlib.redirect_stdout(io.StringIO()),contextlib.redirect_stderr(io.StringIO()):
        t.init()
    data=json.loads((HERE/'schedule.json').read_text())
    plans,d=data['plan'],data['d']
    values,row,early,last,f12=t.terms()
    W=(*values,Q(13,200)-f12)
    assert min(W)>0 and sum(W)+last==Q(13,200)
    amount=weight(plans,d,W)
    stages(amount,W,row,early)
    print('PASS three whole rows and a common subrow, exact price radius',sum(W)+last)
    for k in ('6','7','5'):
        trial=[p.copy() for p in plans]
        trial[-1]={k:d}
        try:weight(trial,d,W)
        except AssertionError:print('REJECT incompatible or excessive skip-12 allocation',k)
        else:raise ArithmeticError('mutation accepted')

if __name__=='__main__':
    if not __debug__ or len(sys.argv)>2 or sys.version_info<(3,11):
        raise SystemExit('Use python3 -IBS continuation.py [EF-archive]')
    main()
