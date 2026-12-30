"""Recompute the original law, profiles and TV. No project import for the
three seed certificates. family.build and point are used as black boxes below.
Run with python3 -IBS upper.py. Nothing is written here.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations as choose, combinations_with_replacement as cwr, product, permutations
from math import comb,prod,factorial,lcm
from hashlib import sha256
import os, platform, sys, runpy, json
assert __debug__
print('native', platform.platform(), sys.version, 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
base=Path(__file__).resolve().parents[1]
def read(name):
    raw=(base/name).read_bytes()
    print(name,sha256(raw).hexdigest())
    def pairs(xs):
        assert len(xs)==len(dict(xs))
        return dict(xs)
    return json.loads(raw,object_pairs_hook=pairs)
A='01234'; I=A[1:]
def words(n):return [''.join(v) for v in cwr(A,n)]
Y=words(5);X=words(4)
def ordered(s):return ''.join(sorted(s))
add={(v,c):ordered(v+c)for v in X for c in A}
K=[44,33,26,20]
pts=list(product(range(4),repeat=2))
ref=(3,3)
directions=[(i,3)for i in range(3)]+[(3,i)for i in range(3)]
zen=Q(35,3);knee=Q(44,9)
orig=read('../exact/data/machine179.json')
def parse(r,transition=False):
    key='next_' if transition else ''
    raw=[r[key+'skip'],*r[key+'read']]
    assert len(raw)==6
    out=Counter()
    for c,t in zip('*'+A,raw,strict=True):
        for j,h in t.items():
            n=int(j)
            assert str(n)==j and n>=0 and Q(h)>0
            if transition:out[c,n]=Q(h)
            else:
                y=Y[n]
                assert c=='*' or c in y
                out[c,y]=Q(h)
    return out
def axis(ax):
    seen=set()
    out=defaultdict(list)
    for code,l,c,y,*h in ax:
        assert code==1 and 0<=l<189 and -1<=c<5 and 0<=y<126 and len(h)==8
        assert (l,c,y) not in seen
        seen.add((l,c,y))
        r=tuple(map(Q,h))
        assert not sum(r[:4]) and not sum(r[4:])
        out[l].append(((('*'+A)[c+1],Y[y]),r))
    return out
def observed(z,c):
    out=Counter()
    for (w,y),x in z.items():
        if w in ('*',c):out[y]+=x
    return out
def prep(z):
    return sum(min(z[c,add[v,c]]for c in A) for v in X)
def norm(z,D):
    assert min(z.values())>=0
    mass=Counter()
    for (c,y),x in z.items():
        if c!='*':assert c in y
        mass[c]+=x
    assert all(mass['*']+mass[c]==D for c in A)
    # 01234 is the only output that could have a read on every c.
    assert min(z[c,A] for c in A)==0
def ints(t,D):
    z=Counter()
    for k,x in t.items():
        a=x*D
        assert a.denominator==1
        if a:z[k]=a.numerator
    return z
def combine(w,z):
    out=Counter()
    for i,x in w.items():
        for k,r in z[i].items():out[k]+=x*r
    return out
@cache
def law(s):
    # Count the subsets using the last position and those avoiding it.
    # Their common minimum includes an extra term only for 01234.
    old=Counter(''.join(v) for v in choose(s,4))
    phi=min(old[A.replace(c,'')]for c in A)
    skip=Counter(''.join(y)for y in choose(s,5))
    skip[A]+=phi
    answer=Counter({('*',y):x for y,x in skip.items() if x})
    for c in A:
        for v,r in old.items():
            n=r-phi*(add[v,c]==A)
            if n:answer[c,add[v,c]]=n
    return answer,comb(len(s)+1,5),comb(len(s),4)-5*phi
def check(s,row,D):
    out,total,best=law(ordered(s))
    assert out.keys()==row.keys() and all(x*D==total*row[k] for k,x in out.items())
    return Q(best,total)
def goal(w,b,p,q):
    # Deficit in units 1/336. The sixth letter retains its order.
    z=w.count('0')
    if len(set(w))==5:
        r=next(c for c in A if w.count(c)==2)
        if r=='0':return Q(68,3) if b=='0' else 4
        if r!=b:return 0
        return Q(32 if w[-1] in '0'+b else 16,3)
    if len(set(w))==4 and z>=2:
        i,=set(I)-set(w)
        return Q(z,3)*(4*(I[p]==i)+(8+(I[q]==i) if b=='0' else Q(7,2) if b==i else 4))
    return 0
def tvpair(x,y):
    # Valid for probability differences, with equal masses.
    return (x-y).total()
def deltaobs(t,k,j,c):
    v=observed(t[k],c)
    v.subtract(observed(t[j],c))
    return {y:x for y,x in v.items()if x}
def audit(doc,ax,d,capfamily,name):
    print('checking',name,d,capfamily,flush=True)
    assert doc['k']==5
    L0,L1,L2=doc['layers']
    assert list(map(len,doc['layers']))==[126,179,189] and L0==orig['layers'][0]
    O0,O1,O2=[[parse(r) for r in ll]for ll in (L0,L1,L2)]
    T0,T1=[[parse(r,True) for r in ll]for ll in (L0,L1)]
    slopes=axis(ax)
    D=lcm(*(x.denominator for ll in (O0,O1,O2,T0,T1) for row in ll for x in row.values()),
          *(x.denominator for l in slopes for k,r in slopes[l]for x in r))
    outer={}
    for ol,tl,sz in ((O0,T0,179),(O1,T1,189)):
        for f,(r,t) in enumerate(zip(ol,tl,strict=True)):
            norm(r,1)
            assert all(0<=l<sz for c,l in t)
            for c in '*'+A:
                assert sum(x for (w,_),x in r.items()if w==c)==sum(x for (w,_),x in t.items()if w==c)
            if sz==189:
                for (b,l),x in t.items():outer.setdefault(l,{})[f,b]=x
            ol[f],tl[f]=ints(r,D),ints(t,D)
    assert set(outer)==set(range(189))
    views=[];mins={};dist={};deltas=[]
    prepvals={k:[] for k in pts};skipmoved=set()
    for l,row in enumerate(O2):
        cards={}
        for p,q in pts:
            z=Counter(row)
            for k,r in slopes[l]:z[k]+=r[p]+r[4+q]
            z=ints(z,D); norm(z,D)
            cards[p,q]=z
            prepvals[p,q].append(prep(z))
        views.append(cards)
        for v in X:
            allow=set(A)
            for z in cards.values():
                val={c:z[c,add[v,c]] for c in A}
                floor=min(val.values())
                allow&={c for c,w in val.items() if w==floor}
            assert allow
            mins[l,v]=allow
        if any({k:x for k,x in z.items()if k[0]=='*'}!={k:x for k,x in cards[ref].items()if k[0]=='*'}for z in cards.values()):skipmoved.add(l)
        a=b=h=0
        for c in A:
            oo={k:observed(v,c) for k,v in cards.items()}
            for (p,q),(u,v) in choose(pts,2):
                value=tvpair(oo[p,q],oo[u,v])
                if p==u:b=max(b,value)
                if q==v:a=max(a,value)
                h=max(h,value)
        if h:dist[l]=Q(a,D),Q(b,D),Q(h,D)
    assert len(mins)==13230
    pset={l for l,(a,b,h) in dist.items()if a}
    qset={l for l,(a,b,h) in dist.items()if b}
    assert [len(pset),len(qset),len(dist)]==[14,8,22] and not pset&qset
    exactP=max(9/d-Q(3,2),Q(5,3)/d,Q(1,7))
    exactQ=Q(3,4)/(Q(75,2)-d)
    assert tuple(max(t) for t in zip(*dist.values()))==(exactP,exactQ,exactP)
    x=5+Q(33,40)*(d-5) if capfamily else d
    assert 9*d/10<=x<=d
    main={170:d,175:x,180:x,185:x}
    own={167,172,177,182}
    for l,weight in main.items():
        index=(l-170)//5
        a=K[index]
        uses={(a,'0'):2*weight/123}
        uses.update({(a+1,b):weight/69 for b in I.replace(I[index],'')})
        assert outer[l]==uses
        assert dist[l][1]==0 and weight*dist[l][0]==(Q(5,3)if l==170 else Q(3,2)if capfamily else 9-3*d/2)
        mass=Q(75,2)-weight
        assert outer[l-3]=={(a,'0'):2*mass/123}
        assert dist[l-3][0]==0 and mass*dist[l-3][1]==Q(3,4)
        i=I[index]
        old=A.replace(i,'')
        for (p,q),z in views[l].items():
            S=z['*',add[old,'0']]
            assert S==sum(x for (c,y),x in z.items()if c=='*')
            assert weight*(D-S-prep(z))==2*D
            if index:
                if i==I[p]:
                    for j in I[1:].replace(i,''):
                        assert weight*deltaobs(views[l],(p,q),(I.index(j),q),'1')[add[old,'0']]==D*(Q(3,2) if capfamily else 9-3*d/2)
                continue
            assert weight*S==D*(weight-3+Q(p!=0,3))
            assert not min(z[c,add[old,c]]for c in A)
            for k in I[1:]:
                v='00'+I[1:].replace(k,'')
                assert weight*min(z[c,add[v,c]]for c in A)==D*Q(k!=I[p],3)
                oo=observed(z,k)
                assert weight*oo[add[old,'0']]==D*(weight-Q(7,3)+Q(5,3)*(I[p] in '1'+k))
                for j in I[1:].replace(k,''):
                    assert weight*oo[add['00'+I[1:].replace(j,''),k]]==D*(Q(1,3)+Q(5,3)*(I[p]==j))
    if capfamily:
        for l in set(dist)-main.keys()-own:
            assert dist[l][0]<=Q(1,7) and dist[l][1]<=Q(3,130)
        assert dist[186][0]==dist[188][0]==Q(1,7)
    pulse={}
    if capfamily:
        m=Q(75,2)-x
        pulse={172:Q(1),177:Q(-1),173:-m/45,178:m/45}
        ratios=[]
        assert {l:outer[l] for l in pulse}=={172:{(33,'0'):2*m/123},177:{(26,'0'):2*m/123},
                                            173:{(34,'0'):Q(15,23)},178:{(27,'0'):Q(15,23)}}
        for l,h in pulse.items():
            assert dist[l][0]==0 and dist[l][1]==abs(h)*3/(4*m)
            radius=min(Q(z[c,add[v,c]],D) for v in ('0001','0004')for z in views[l].values() for c in A)
            ratios.append(radius)
            assert radius>=Q(1,100) and (d!=zen or radius>=Q(1,18))
            assert any(deltaobs(views[l],(0,1),(0,2),c)for c in A)
            for k,z in views[l].items():
                for sign in (-1,1):
                    t=Counter(z)
                    for c in A:
                        t[c,add['0001',c]]+=D*sign*h/100
                        t[c,add['0004',c]]-=D*sign*h/100
                    norm(t,D)
                    assert prep(t)==prepvals[k][l]
        assert deltaobs(views[172],(0,0),(0,3),'2')=={'00012':3*D/(4*m),'00024':-3*D/(4*m)}
        print('PASS q perturbation radii',*ratios,'and direction 172')
    print('PASS minima, movers, incidence, local equalities, TV',exactP,exactQ,exactP,'varying skips',sorted(skipmoved),flush=True)
    # Check all joint laws as affine polynomials instead of evaluating only test points.
    stops={};reach=set();rows=0;averages=Counter();peak=Counter();patterns=Counter()
    pre0=list(map(prep,O0)); pre1=list(map(prep,O1))
    v0=[t[ref] for t in views]
    deriv=[[] for _ in directions]
    for i,k in enumerate(directions):
        for tab in views:
            v=Counter(tab[k]);v.subtract(tab[ref])
            deriv[i].append({a:b for a,b in v.items()if b})
    for iy,y in enumerate(Y):
        assert check(y,O0[iy],D)==Q(pre0[iy],D)
        size=factorial(5)//prod(factorial(y.count(c))for c in A)
        for c in A:
            w=y+c
            m=observed(T0[iy],c)
            reach.update(m.keys())
            assert check(w,combine(m,O1),D**2)==Q(sum(x*pre1[i]for i,x in m.items()),D**2)
            pi=tuple(Q(672,D)*(Q(m[i],82)-Q(m[i+1],92))for i in K)
            patterns[pi]+=1
            r=combine(m,T1)
            for b in A:
                z=observed(r,b)
                assert z.total()==D**2
                assert not sum(z[l]*h for l,h in pulse.items())
                old=check(w+b,combine(z,v0),D**3)
                for diff in deriv:assert not any(combine(z,diff).values())
                for k,v in prepvals.items():
                    val=old-Q(sum(x*v[i] for i,x in z.items()),D**3)
                    assert 336*val==goal(w,b,*k)
                    averages[k]+=val*size
                    peak[k]=max(peak[k],val)
                rows+=1
    assert rows==3150 and reach==set(range(179))
    assert patterns==Counter({(0,)*4:625,(1,)*4:5})
    assert set(peak.values())=={Q(17,252)}
    assert set(averages.values())=={Q(48,15625)*5**7}
    print('PASS prefix layers, 3150 affine laws, 50400 corner deficits, mean 48/15625, peak 17/252','pulse cancellation PASS'if capfamily else '',flush=True)
    return D,outer,mins,views,dist,doc

def seed(name):
    return read(name+'.json'),read(name+'-axes.json')

cap,ax=seed('read-limit89/cap')
right=audit(cap,ax,zen,True,'cap')
left=audit(*seed('limit189/pair-4'),Q(4),False,'pair-4')
mid=audit(*seed('limit189/pair-5'),Q(5),False,'pair-5')
make=runpy.run_path(str(base/'read-limit89/family.py'))['build']
start=audit(*make(Q(5)),Q(5),True,'cap(5)')

def cross(a,b,lo,hi):
    D,T,m,v,s,doc=a; DD,TT,mm,vv,ss,doc2=b
    assert doc['layers'][0]==doc2['layers'][0]
    for x,y in zip(doc['layers'][1],doc2['layers'][1],strict=True):assert parse(x)==parse(y)
    assert all(m[key]&mm[key] for key in m)
    assert s.keys()==ss.keys()
    diff={}
    for l,(ta,tb) in enumerate(zip(v,vv,strict=True)):
        if all(all(ta[k][y]*DD==tb[k][y]*D for y in ta[k].keys()|tb[k].keys())for k in pts):continue
        ratios={TT[l][u]/x for u,x in T[l].items()}
        r,=ratios
        assert r>0 and {u:x*r for u,x in T[l].items()}==TT[l]
        diff[l]=r
    assert len(diff)==(21 if lo==4 else 8)
    print('PASS 13230 common old-part minima of 32 corners, proportional columns for',sorted(diff))
    for l in s:
        r=diff.get(l,Q(1))
        assert bool(s[l][1])==bool(ss[l][1])
        q=bool(s[l][1])
        x,y=s[l][q],ss[l][q]
        assert x>0 and y>0
        if q:n0=n1=Q(3);m0,m1=150-4*lo,150-4*hi
        elif lo==4 and l!=170:n0,n1,m0,m1=Q(3),Q(3,2),lo,hi
        else:n0=n1=Q(5,3);m0,m1=lo,hi
        assert min(n0-m0*x,r*n0+n1-r*m0*y-m1*x,r*(n1-m1*y))>=0
        def signs(tab):
            for i,j in permutations(range(4),2):
                k,w=((0,i),(0,j)) if q else ((i,0),(j,0))
                for c in A:
                    for yy,t in deltaobs(tab[l],k,w,c).items():
                        if t>0:yield i,j,c,yy
        assert set(signs(v))&set(signs(vv))
    assert diff[170]==hi/lo and diff[167]==(150-4*hi)/(150-4*lo)
    if lo==4:assert all(diff[l]==hi/lo for l in (175,180,185))
    for i,j,c in product(range(4),range(4),A):
        u=deltaobs(v[167],(0,i),(0,j),c)
        w=deltaobs(vv[167],(0,i),(0,j),c)
        assert all(u.get(y,0)*DD==diff[167]*w.get(y,0)*D for y in u.keys()|w.keys())
    print('PASS full interval',lo,hi,'via 66 nonnegative coefficients, 22 common directions and exactly rescaled 167')
cross(left,mid,Q(4),Q(5))
cross(start,right,Q(5),zen)

def transfer(b,d):
    D,T,_,v,_,doc=right
    DD,TT,_,vv,_,doc2=b
    t=(zen-d)/(zen-5)
    increment=Counter()
    for pos,(j,s,u) in enumerate(zip((170,175,180,185),(29,23,21,20),(139,137,135,134),strict=True)):
        w=zen if not pos else Q(21,2)
        m=Q(75,2)-w
        old=A.replace(I[pos],'')
        ds=t*[Q(20,3),Q(40,9),Q(),Q()][pos]
        du=t*[Q(),Q(19,18),Q(11,2),Q(11,2)][pos]
        assert w-ds-du==(d if not pos else 5+Q(33,40)*(d-5))
        n=j-3
        k=K[pos]
        for p,q in pts:
            S=v[s][p,q];U=v[u][p,q]
            assert S==Counter({('*',add[old,'0']):D})
            assert U==Counter({(c,add[old,c]):D for c in A})
            for l,mass,sign in [(j,w,-1),(n,m,1)]:
                z=Counter({a:mass*x for a,x in v[l][p,q].items()})
                for anchor,x in ((S,ds),(U,du)):
                    z.update({a:sign*x*r for a,r in anchor.items()})
                assert min(z.values())>=0
                assert z==Counter({a:(mass+sign*(ds+du))*x*D/DD for a,x in vv[l][p,q].items()})
        for l,sign in ((n,1),(j,-1)):increment[l,k,'0']=2*(ds+du)*sign/123
        for c in I.replace(I[pos],''):
            for l,x in [(j,-ds-du),(s,ds),(u,du)]:increment[l,k+1,c]=x/69
    assert doc['layers'][0]==doc2['layers'][0]
    for x,y in zip(doc['layers'][1],doc2['layers'][1],strict=True):assert parse(x)==parse(y)
    for l,row in T.items():
        for k,c in row.keys()|TT[l].keys()|{(k,c)for j,k,c in increment if j==l}:
            assert TT[l].get((k,c),0)==row.get((k,c),0)+increment[l,k,c]
        if l not in (170,175,180,185,167,172,177,182):
            for k in pts:
                assert all(v[l][k][y]*DD==vv[l][k][y]*D for y in v[l][k].keys()|vv[l][k].keys())
    print('PASS all incoming transfers, unit labels, removed and returned weighted laws at d',d)
transfer(start,Q(5))
for file in ['read-limit89/family.py','read-limit89/exact-q.py','limit189/arc.py']:
    print(file,sha256((base/file).read_bytes()).hexdigest())
for d in (Q(5001,1000),Q(125,17),Q(25,3),Q(11),zen-Q(1,10**18)):
    transfer(audit(*make(d),d,True,'cap(d)'),d)
assert make(zen)==(cap,ax)
env=runpy.run_path(str(base/'limit189/arc.py'))
ends=[env['a']['load'](str(base/'limit189'/s))for s in ('pair-4','pair-5')]
rho=env['ratios'](ends,Q(4),Q(5))
for d in (knee-Q(1,10**9),knee,knee+Q(1,10**9)):
    doc,axes=env['data'](d,ends,rho,Q(4),Q(5))
    audit(doc,env['a']['serial'](axes),d,False,'pair(d)')

H={172:Q(1),177:Q(-1),173:Q(-3,5),178:Q(3,5)}
point=runpy.run_path(str(base/'read-limit89/exact-q.py'))['point']
def call(B,p,q):
    doc=point(B,p,q)
    D,_,_,views,_,_=right
    assert doc['layers'][:2]==cap['layers'][:2]
    h=min(Q(1,100),(B-Q(1,36))*q[0])
    for l,row in enumerate(doc['layers'][2]):
        z=parse(row);norm(z,1)
        t=Counter()
        for i,j in pts:
            if not (p[i] and q[j]):continue
            for y,r in views[l][i,j].items():t[y]+=Q(r,D)*p[i]*q[j]
        if l in H and h:
            for c in A:
                t[c,add['0001',c]]+=h*H[l]
                t[c,add['0004',c]]-=h*H[l]
        assert t==z
    return observed(parse(doc['layers'][2][172]),'2')
p=(Q(1,6),Q(1,4),Q(1,3),Q(1,4))
for B in (Q(9,310),Q(9,310)+Q(1,10**18),Q(1,25),Q(1,20),Q(1,7),Q(1),Q(11),Q(10**100)):
    call(B,p,tuple(reversed(p)))
    r=Q(1,100)/(B-Q(1,36))
    t=min(Q(1,2),r/2)
    v=call(B,p,(0,0,0,1))
    w=call(B,p,(t,0,0,1-t))
    assert tvpair(v,w)==B*t
    if r<=1:call(B,p,(r,0,0,1-r))
    call(B,p,(1,0,0,0))
    print('PASS exact-q API',B)

# Two counterexamples to stronger equality claims. Use only old parts with
# constant shift across all inputs. Recheck exact preparations after the shift.
def shifted(cert,p,q,m,h):
    D,_,_,V,_,_=cert
    f={172:Q(1),177:Q(-1),173:-m/45,178:m/45}
    assert abs(h)<=Q(1,100)
    out={}
    for l,row in enumerate(V):
        z=Counter()
        for i,j in pts:
            if not (p[i] and q[j]):continue
            for y,r in row[i,j].items():z[y]+=Q(r,D)*p[i]*q[j]
        actual=prep(z)
        if l in f:
            for c in A:
                z[c,add['0001',c]]+=h*f[l]
                z[c,add['0004',c]]-=h*f[l]
        norm(z,1)
        assert prep(z)==actual
        for c in A:out[l,c]=observed(z,c)
    return out
verts=[tuple(Q(i==j) for i in range(4))for j in range(4)]
half=(Q(1,2),0,0,Q(1,2))
def nonlinear(p,q):
    h=p[0]*(1-p[0])*q[0]*(1-q[0])/1000
    return shifted(right,p,q,Q(27),h)
for q in verts+[half]:
    P=verts+[half]
    data=[nonlinear(p,q)for p in P]
    moved={l for l,c in data[0] if any(v[l,c]!=data[0][l,c]for v in data)}
    expected={l for l,(a,b,x) in right[4].items()if a}
    assert moved==(expected if q in verts else expected|H.keys())
    print('PASS nonlinear example at q1',q[0],'slice price',len(moved))
assert Q(1,36)+Q(1,4000)<Q(9,310)
assert Q(1,36)+Q(1,2000)<Q(1,7)
d=Q(11)
B=Q(1,5)
m=Q(75,2)-5-Q(33,40)*(d-5)
witness=audit(*make(d),d,True,'joint optimum only')
assert Q(1,7)<Q(5,3)/d<B
t=Q(1,200)/(B-Q(3,4)/m)
q=(t,0,0,1-t)
a=shifted(witness,half,verts[3],m,Q())
b=shifted(witness,half,q,m,min(Q(1,100),(B-Q(3,4)/m)*q[0]))
assert tvpair(a[172,'2'],b[172,'2'])==B*t
print('PASS exact B=1/5, joint optimum 1/5, nonminimal Lp=5/33')
