"""Check the capacity inequalities in the two exchanges, using exact fractions.

This is an arithmetic check and a reproducible extraction from EF. It does
not verify the mathematical argument about exchanging trajectories.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from itertools import combinations,product
from math import comb
from tempfile import TemporaryDirectory
import hashlib,sys,zipfile

HERE=Path(__file__).resolve().parent
EF='85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'
def load():
    src=HERE.parent/'EF/upload/private-weights-lean.zip'
    if len(sys.argv)==2:
        src=Path(sys.argv[1])
    with src.open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()==EF
    with TemporaryDirectory() as td,zipfile.ZipFile(src) as z:
        for name in z.namelist():
            if (name.startswith(('convert/','codec/')) and name.endswith(('.py','.json'))) or \
               name=='codec/data/50000.d15v3':
                z.extract(name,td)
        sys.path.insert(0,str(Path(td)/'convert'))
        from bind import Binding,Graph,multiplicities,child_name,Y_INDEX,active,vectors
        from graph import counts,add,A,BYTE,S
        obj=Graph('50000')
        assert obj.b==7 and not obj.split
        return obj,Binding(obj),multiplicities,child_name,Y_INDEX,active,vectors,counts,add,A,BYTE,S

def show(name,x):
    print(name,x,format(float(x),'.12g'))

@lru_cache(None)
def level(u):
    t=sum(u)
    mult=dict(multiplicities(u))
    mass={g:m*b.B.get(child(7,t,g),0) for g,m in mult.items() if u!=g}
    mass[u]=U-sum(mass.values())
    assert min(mass.values())>=0
    return mult,mass

@lru_cache(None)
def edges(u,a):
    m0,d0=level(u)
    t=sum(u)
    v=add(u,a)
    m1,d1=level(v)
    # Entries are UNconditional integer transfers on the current true word.
    res=Counter(d1)
    out={}
    for g,m in m0.items():
        for i in [S,a]:
            row=Counter()
            out[g,i]=row
            for key,amount in b.moves.get((child(7,t,g),i),{}).items():
                r=key[1] if t<6 else key[0]
                assert key==child(7,t+1,r) and r in m1
                row[r]+=amount*m
            res.subtract(row)
    assert not out[u,a] and min(res.values())>=0
    out[u,a]=+res
    for g,mass in d0.items():
        assert sum(out[g,a].values())+sum(out[g,S].values())==mass
    return out

@lru_cache(None)
def actual(seq):
    # seq holds actual positions 6 through 12. It uses S exactly where a
    # position is skipped. Assign zeros to skipped values as one completion.
    p={bytes(5):Q(1)}
    u=bytes(5)
    for i in seq:
        a=i if i!=S else 0
        transfer=edges(u,a)
        _,mass=level(u)
        new=Counter()
        for g,prob in p.items():
            assert prob>0 and mass[g]>0
            for r,num in transfer[g,i].items():
                new[r]+=prob*num/mass[g]
        u=add(u,a)
        p=new
    # This ratio is independent of unseen letters. Check by relifting below.
    return u,p

def multiplier(u,p):
    m,d=level(u)
    return {g:prob*m[g]*U/d[g] for g,prob in p.items()}

def coefficient(word,missing=()):
    seq=bytes(S if i+6 in missing else a for i,a in enumerate(word))
    u,p=actual(seq)
    assert len(seq)==7
    return multiplier(u,p)

def entry(g,h,y):
    # Mass per copy at a transcript in the final three positions.
    if (g,h) not in b.Q:return Q(0)
    table,_,inverse=b.Q[g,h]
    return Q(table.get(inverse[Y_INDEX[y]],0),U)

def total(g,h):
    if sum(g)<7 or S in h:
        return Q(b.paid.get((g,h),0),U)
    step=Q(level(g)[1][g],U)
    for j in range(len(h)):
        step-=Q(b.paid.get((g,h[:j]+BYTE[S]),0),U)
    assert step>=0
    return step

def marginal(c,h,y=None):
    if not h:
        return sum(c[g]*Q(b.B[g,b''] if sum(g)<7 else level(g)[1][g],U) for g in c)
    return sum(k*(total(g,h) if y is None else entry(g,h,y)) for g,k in c.items())

def common_tests():
    base=bytes(7)
    masks=list(combinations((9,10,11,12),2))
    t=bytes([3,0,0,0,0])
    Y=bytes([5,0,0,0,0])
    z=bytes([4,0,0,0,0])
    c=coefficient(base)
    R=bytes([0])
    K=bytes([S])
    p12=marginal(c,b'')
    p13=marginal(c,R)
    p14=marginal(c,R+R)
    L=marginal(c,R+R+K,Y)
    S14=p13-p14
    S15=marginal(c,R+K+K,Y)
    assert S14==marginal(c,R+K,Y)
    for key,v in zip(('F12','F13','F14','L','S','S_s','S_r'),(p12,p13,p14,L,S14,S15,S14-S15)):
        show(key,v)
    assert Q(377,10000)<p13<Q(379,10000) and Q(1605102442283127218039,56932761600000000000000)<p13
    # All 128 actual mask coefficients partition the arriving copy mass.
    contributions=Counter()
    for seq in product((0,S),repeat=7):
        u,p=actual(bytes(seq))
        contributions.update(multiplier(u,p))
    m,d=level(counts(base))
    assert all(contributions[g]==(m[g] if d[g] else 0) for g in m)
    M=comb(7,3)-c.get(t,0)-sum(coefficient(base,j).get(t,0) for j in masks)
    alpha=(p14-L)/M
    avail=entry(t,R+R+K,Y)
    show('M',M)
    show('alpha',alpha)
    show('partial',avail)
    assert 0<alpha<avail and avail==Q(5798370857462591,6486480000000000000)
    req=[]
    slots=0
    for u in vectors(7):
        if u[0]<3:continue
        support=list(active((u,R+R)))
        for a in A:
            y=add(z,a)
            slots+=len(support)
            rem=Q(comb(u[0]+7,4),3003)-sum(mult*entry(v,h+BYTE[a],y) for (v,h),mult in support)
            if u==counts(base):
                assert rem>=0
                continue
            req.append(rem/comb(u[0],3))
    assert len(req)==69*5
    show('full informed minimum ratio',min(req))
    print('capacity terms',slots)
    assert min(req)==Q(27510287938172399,32432400000000000000)>alpha
    # The compensation must know the *order* of the true prefix. Only the
    # last informed state is split, so it can remember the required order.
    def compensate(seq):
        def excluded(j):
            return coefficient(seq,j).get(t,0)
        m=comb(seq.count(0),3)
        left=m-excluded(())-sum(excluded(j) for j in masks)
        assert 0<=left<=m
        return alpha*left
    assert compensate(base)==p14-L
    first=compensate(bytes([1])+bytes(6))
    last=compensate(bytes(6)+bytes([1]))
    show('1000000,00',first)
    show('0000001,00',last)
    assert Q(12804,10**6)<first<Q(12805,10**6)
    assert Q(12787,10**6)<last<Q(12788,10**6)<first
    # The second exchange. Never use an altered read14 in this capacity test.
    b13=Q(21,10000)
    s13=Q(11,10000)
    beta={j:Q(65,100000) for j in masks[:-1]}
    beta[masks[-1]]=S14-b13-sum(beta.values())
    rho=(S15-s13)/(S14-b13)
    assert 0<rho<1 and min(beta.values())>0
    show('beta11,12',beta[masks[-1]])
    show('sigma',rho)
    # For every alternative current input the stopped mass can be supplied.
    # The row with the observed prefix and this input has no other answer.
    for j in [(13,)]+masks:
        cj=c if j==(13,) else coefficient(base,j)
        h=K if j==(13,) else R
        w=b13 if j==(13,) else beta[j]
        for a in A:
            paid=marginal(cj,h+BYTE[a])
            assert paid==marginal(cj,h+BYTE[a],add(z,a))>=w
    show('skip13 supply',marginal(c,K+R+K,Y))
    assert marginal(c,K+R+K,Y)>=b13
    for j,bj in beta.items():
        avail=marginal(coefficient(base,j),R+R+K,Y)
        assert avail>=bj
        show('margin '+str(j),avail-bj)
    # Check all labelled neighbours individually, without pooling letters.
    required=[]
    neighbours=[(13,)]+[(i,) for i in range(9,13)]+masks
    for support in [()]+neighbours:
        for values in product(range(1,5),repeat=len(support)):
            seq=bytearray(8)
            for i,a in zip(support,values):
                seq[i-6]=a
            coef=coefficient(bytes(seq[:7]))
            k=BYTE[seq[7]]+K
            demand=sum(v for j,v in beta.items() if set(support)<=set(j))
            total14=demand+(b13 if set(support)<={13} else 0)
            skip15=rho*demand+(s13 if set(support)<={13} else 0)
            spare=[marginal(coef,k,Y)-total14,marginal(coef,k+K,Y)-skip15]
            for a in A:
                spare.append(marginal(coef,k+BYTE[a],add(z,a))-(total14-skip15))
            assert min(spare)>=0
            if not support:
                assert total14==S14 and skip15==S15 and max(spare)==0
            else:
                required.append((support,min(spare)))
    assert len(required)==116
    for j,what in [(1,'skip13 neighbours'),(0,'pair neighbours')]:
        v=min(n for sup,n in required if ((13 in sup)==bool(j)))
        show(what+' spare',v)
        assert v>(Q(9,1000000) if j else Q(298,1000000))
    print('PASS 70 labelled histograms, 350 last inputs, 128 masks, 116 labelled neighbours, exact exchange budgets')
    return p13

if __name__=='__main__':
    if not __debug__ or len(sys.argv)>2 or sys.version_info<(3,11):
        raise SystemExit('Use python3 -IBS exchange.py [EF-archive]')
    obj,b,multiplicities,child,Y_INDEX,active,vectors,counts,add,A,BYTE,S=load()
    U=obj.unit
    common_tests()
