"""Exact endpoint checks for the degree/price study. Run from unrestricted.
nice -n 15 python3 -IBS ref-closed/degree/verify.py
Uses only the local JSON certificates and our own independent check.py.
"""
from pathlib import Path
import io, contextlib, hashlib, time
path0=Path(__file__).resolve()
source=path0.parent.parent/'check.py'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='6a584cfb2005e834b0f67ebe435f81a09fdc6ad3f6b8a705ac67b4544d77638b'
print('verifier',hashlib.sha256(path0.read_bytes()).hexdigest())
with contextlib.redirect_stdout(io.StringIO()) as archive:
    __file__=str(source)
    exec(compile(source.read_bytes(),__file__,'exec'))
for j,s in enumerate(archive.getvalue().splitlines(),1):
    if j in (1,2,3,8,64,65,66):print(s)
assert __debug__
def scaled(i):
    return int(12*M[i])
def T(j):return '000'+str(j)
def S(i,j):return '000'+''.join(str(k) for k in I if k not in (i,j))
def row_atoms(i):
    return [T(j) for j in I if j!=i]+[S(i,j) for j in I if j!=i]
def idx(i,t):
    return E[i]+t
def raw(l,c,y,p,q):
    return F(S8[l][c].get(y,0)+delta(get(l,c,y),p-1,q-1),D)
def full(i,t):
    return scaled(i) if t==0 else 540
def readold(i,j,c,p,q,t=0):
    return full(i,t)*raw(idx(i,t),c,add(T(j),c),p,q)
def skip(i,j,p,q,t=0):
    return full(i,t)*raw(idx(i,t),-1,S(i,j),p,q)
def baseT(i,j,q):return F(27+3*(q==i)+9*(q==j))
# Residue formulas obtained from scaled raw reads at every input and vertex.
def resid(i,j,c,q):
    if c==i or (i==1 and c==0):return 0
    if c==0: c=1
    return 12*(1-(q==j)-(q==i and c==j))
def rawvec(i,c,p,q,t):
    x=defaultdict(F)
    for r in (-1,c):
        for y in S8[idx(i,t)][r]:
            x[y]+=full(i,t)*raw(idx(i,t),r,y,p,q)
    return x
def diff(x,y):
    return {k:x.get(k,0)-y.get(k,0) for k in set(x)|set(y) if x.get(k,0)!=y.get(k,0)}
def observedvec(d,c):
    x=defaultdict(F)
    for key,v in d.items():
        y=add(key,c) if len(key)==4 else key
        x[y]+=v
    return x
def plus(x,y):
    return {k:x.get(k,0)+y.get(k,0) for k in set(x)|set(y)}
def scalevec(x,t):
    return {k:v*t for k,v in x.items()}
def av(i,q,p=1):
    return {**{T(j):baseT(i,j,q) for j in I if j!=i},**{S(i,j):skip(i,j,p,q) for j in I if j!=i}}
totals={1:182,2:257,3:288,4:281}
for i in I:
    print('base variable mass i',i,totals[i],'divisor',scaled(i),'skip by edge',{j:str(skip(i,j,1,1)) for j in I if j!=i})
    for p,q in product(I,repeat=2):
        assert sum(av(i,q,p).values())==totals[i]
        for j in I:
            if j==i:continue
            assert skip(i,j,p,q)==skip(i,j,1,1)
            assert skip(i,j,p,q)+skip(i,j,p,q,1)==108
            assert skip(i,j,p,q)+skip(j,i,p,q)==108
            for c in A:
                a=readold(i,j,c,p,q)
                assert a==baseT(i,j,q)+resid(i,j,c,q),(i,j,c,p,q,a,baseT(i,j,q),resid(i,j,c,q))
                assert readold(i,j,c,p,q,1)+a==72
            assert max(resid(i,j,c,q) for c in A)==12*(q!=j)
        for c in A:
            assert sum(resid(i,j,c,q) for j in I if j!=i) in (0,24)
            for t in (0,1):
                baseline=diff(rawvec(i,c,p,q,t),rawvec(i,c,p,1,t))
                expected=observedvec({T(j):((-1)**t)*(readold(i,j,c,p,q)-readold(i,j,c,p,1)) for j in I if j!=i},c)
                assert baseline=={y:w for y,w in expected.items() if w}
    assert max(tv(diff({j:resid(i,j,c,q) for j in I if j!=i},{j:resid(i,j,c,r) for j in I if j!=i})) for c in A for q,r in choose(I,2))==12
print('All scaled read, skip, residual, support and complementary slope formulas PASS')
# Scaled branch masses as functions of a vertex q and t in {0,1}.
def assignment(q,t):
    q1,q2,q3,q4=[F(k==q) for k in I]
    u={i:{} for i in I}
    u[1]={'0002':37*(1-t),'0003':37*t,'0004':37*(1-t),
          '00034':108*t,'00024':108*(1-t),'00023':37*t}
    for i in (2,3,4):
        u[i]['0001']=28+8*q1
        for j in (2,3,4):
            if j!=i:u[i][T(j)]=42+12*(q==j)-F(u[1][T(j)],2)
        u[i][S(i,1)]=108-u[1][S(i,1)]
    b=totals[2]-sum(u[2].values())
    c=totals[3]-sum(u[3].values())
    s=F(3,2)+F(125,2)*t
    u[2]['00014']=s
    u[2]['00013']=b-s
    u[3]['00014']=108-s
    u[3]['00012']=c-108+s
    u[4]['00013']=108-b+s
    u[4]['00012']=216-c-s
    return u
def change(i,q,t):return diff(assignment(q,t)[i],av(i,q))
def model(i,off,c,p,q,t):
    return plus(rawvec(i,c,p,q,off),scalevec(observedvec(change(i,q,t),c),(-1)**off))
def min_slack(i,off,c,key,p,q,t):
    y=key if c==-1 else add(key,c)
    old=raw(idx(i,off),c,y,p,q)*full(i,off)
    return old+(-1)**off*change(i,q,t).get(key,0)
for q,t in product(I,(0,1)):
    dat=assignment(q,t)
    for i in I:
        assert set(dat[i])==set(row_atoms(i))
        assert sum(dat[i].values())==totals[i]
        assert sum(change(i,q,t).values())==0
        for j in I:
            if i==j: continue
            assert dat[i][S(i,j)]+dat[j][S(i,j)]==108
            assert 0<=dat[i][S(i,j)]<=108
            assert 0<=dat[i][T(j)]<=60+12*(q==j)
        for off,p in product((0,1),I):
            for key in row_atoms(i):
                for c in (A if len(key)==4 else [-1]):
                    assert min_slack(i,off,c,key,p,q,t)>=0
    for atom in set().union(*(set(d) for d in dat.values())):
        assert sum(change(i,q,t).get(atom,0) for i in I)==0
    for j in I:
        assert sum(dat[i][T(j)] for i in I if i!=j)==84+24*(j==q)
print('All 8 assignments at 4 p vertices, all 5 inputs: nonnegative, row and aggregate mass cancellation PASS')
for i in I:
    fixed=max(tv(diff(model(i,0,c,1,q,0),model(i,0,c,1,r,0)))
              for c in A for q,r in choose(I,2))
    tscale=max(tv(diff(model(i,0,c,1,q,1),model(i,0,c,1,q,0)))
              for c in A for q in I)
    print('scaled slopes i',i,'fixed q',str(fixed),'t',str(tscale))
    for c in A:
        dt=diff(model(i,0,c,1,1,1),model(i,0,c,1,1,0))
        for off,q,p in product((0,1),I,I):
            assert diff(model(i,off,c,p,q,1),model(i,off,c,p,q,0))==scalevec(dt,(-1)**off)
            assert diff(model(i,off,c,p,q,0),model(i,off,c,p,1,0))==scalevec(diff(model(i,0,c,1,q,0),model(i,0,c,1,1,0)),(-1)**off)
    if i==1:
        assert fixed==12 and tscale==182
        dx=diff(model(1,0,4,1,2,0),model(1,0,4,1,3,0))
        dt=diff(model(1,0,4,1,1,1),model(1,0,4,1,1,0))
        assert tv(dx)==12 and tv(dt)==182 and tv(plus(dx,dt))==194
        print('row1 c4 fixed q3 -> q2', {k:str(v) for k,v in sorted(dx.items())})
        print('row1 c4 increment t', {k:str(v) for k,v in sorted(dt.items())})
    else:
        assert fixed<=24 and tscale<=145
        assert diff(model(i,0,i,1,1,0),model(i,0,i,1,4,0))[add('0001',i)]==8
for i in (2,3):
    for off in (0,1):
        m=min(min_slack(i,off,c,key,p,q,t)
              for c,p,q,t,key in product(A,I,I,(0,1),('0001','0004')))
        print('minimum spare weighted reads',idx(i,off),str(m))
        assert m>=18
assert F(24,324)+F(145,324)*((F(212,7)-12)/182)+F(1,1000)<F(1,7)
assert F(145*212,324*182)<1
# Low interval auxiliary direction.
for i in (1,2):
    for off in (0,1):
        d=min(readold(i,j,c,p,q,off) for j,c,p,q in product((3,4),A,I,I))
        assert d>=27
        assert Qall[idx(i,off)]*full(i,off)==9
        print('low interval',idx(i,off),'scaled lower bound',str(d))
assert slopes(167,0,7,6)=={'00003':F(9,212),'00004':F(-9,212)}
assert F(7,270)+F(212,540*7)<F(1,7)
print('Auxiliary directions and slope comparisons PASS')
print('CPU seconds',round(time.process_time()-started,3))

# Compress the q-critical label by moving its common prepared U1 to label 139.
assert not S8[139][-1] and 139 not in Pall and 139 not in Qall
assert all(S8[139][c]=={add('0234',c):D} for c in A)
assert {c:mins[167,c,add('0234',c)]*212 for c in A}=={0:30,1:30,2:6,3:6,4:6}
assert F(N7[44][0][167],K)==F(106,369) and 139 not in N7[44][0]
assert F(106,369)*F(206,212)==F(103,369) and F(106,369)*F(6,212)==F(1,123)
for c,q,t in product(A,I,(0,1)):
    x=model(1,0,c,1,q,t)
    assert x[add('0234',c)]>=6
    x[add('0234',c)]-=6
    assert min(x.values())>=0 and sum(x.values())==206
assert F(24,324)+F(145,324)*((F(206,7)-12)/182)+F(1,1000)<F(1,7)
assert F(145*206,324*182)<1
assert F(7,270)+F(206,540*7)<F(1,7)
print('Compression 167 -> 139 valid, 206 remaining, N1 mass 103/369, 139 mass 1/123')
print('Degree interval through (182*K_D+12)/206: finite premises PASS')
print('Final CPU seconds', round(time.process_time()-started,3))
