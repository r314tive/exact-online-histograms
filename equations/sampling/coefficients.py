"""Independent integer identity check of section 12. No imports from the project.
Rows are coefficients in the basis (1,p1,p2,p3,q1,q2,q3,x,y). Masses on
reads refer to old parts, not final outputs. Use conditional hypergeometric
formulas instead of enumerating subsets of positions.
"""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,prod,lcm
from functools import cache
from hashlib import sha256
import json,gzip
if not __debug__: raise SystemExit('enable assertions')
src=Path(__file__).resolve().parent
def get(f,expected):
    raw=(src/f).read_bytes()
    assert sha256(raw).hexdigest()==expected
    print(expected,f)
    def pairs(t):
        assert len(dict(t))==len(t)
        return dict(t)
    return json.loads(gzip.decompress(raw) if f.endswith('.gz') else raw,object_pairs_hook=pairs)
cap,axes=get('cap.json.gz','f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702')
mem=get('machine179.json','954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0')
sig=get('sixteen.json','f47199c75ac0e7be6e8d0a0d7979e50896636d1988f2845ee9e736ce9ce5052c')
assert cap['k']==mem['k']==5 and cap['layers'][0]==mem['layers'][0]
assert [len(x) for x in cap['layers']]==[126,179,188]
A=range(5)
def hist(w):
    return tuple(w.count(i) for i in A)
letters=Counter(tuple(sorted(x)) for x in product(A,repeat=5))
H=[hist(w) for w in sorted(letters)]
V=[hist(w) for w in sorted(set(tuple(sorted(x)) for x in product(A,repeat=4)))]
assert len(H)==126 and len(V)==70
def old(y,c):
    if c<0:return y
    assert y[c]>0
    return tuple(v-(i==c) for i,v in enumerate(y))
def include(v,c):
    return tuple(k+(i==c) for i,k in enumerate(v))
def chart(p):
    x,y,z=p
    return (x*(x*x-1),y*(y*y-1),z*(z*z-1),
            x*y+y*z+z*x+x*y*y+x*x*z+y*z*z+2*x*y*z)
zeros={p for p in product((-1,0,1),repeat=3) if not any(chart(p))}
roots={tuple(Q(v+3,16) for v in p)+(Q(7-sum(p),16),) for p in zeros}
assert len(roots)==len(sig['barycentric'])==16
assert roots=={tuple(map(Q,r)) for r in sig['barycentric']} and min(map(min,roots))>0
assert 32768>max(13**3+13,3*169*14+2*13**3,32*(13*14+13*27+2*13**2),32*(3*13**2+1))
# Degree at most three in each variable, so four levels suffice to check identity.
for p in product(range(4),repeat=3):
    gx,gy,gz,h=chart(p)
    exported=[sum(Q(a)*prod(x**i for x,i in zip(p,m,strict=True)) for a,m in poly) for poly in sig['polynomials']]
    assert exported==[-gx,-gy,h,-gz]
assert all(len(m)==3 and min(m)>=0 and sum(m)<=3 for poly in sig['polynomials'] for a,m in poly)
print('sixteen.json basis (-g1,-g2,h,-g3) verified')
print('Interior grid and bounds OK',len(roots))
zero=(0,)*9
def scalar(x):
    return (x,)+(0,)*8
def plus(a,b,t=1):
    return tuple(x+t*y for x,y in zip(a,b,strict=True))
def vecsum(L):
    q=zero
    for v in L:q=plus(q,v)
    return q
def low(v):
    # true minimum over Delta^2 x [-1,1]^2
    return v[0]+min(0,*v[1:4])+min(0,*v[4:7])-abs(v[7])-abs(v[8])
def high(v):return -low(tuple(-c for c in v))
wts={177:324,178:-540,182:-324,183:540}
delta={}
for t,l,c,ix,*nums in axes:
    assert t==1 and 0<=l<188 and c in range(-1,5) and 0<=ix<126
    f=list(map(Q,nums))
    assert len(f)==8 and sum(f[:4])==sum(f[4:])==0
    key=l,c,old(H[ix],c)
    assert key not in delta
    delta[key]=(f[3]+f[7],*(f[j]-f[3] for j in range(3)),*(f[4+j]-f[7] for j in range(3)),0,0)
assert len(delta)==334
def addchange(l,c,h,b,x,y):
    key=l,c,h
    delta[key]=plus(delta.get(key,zero),(Q(b,wts[l]),0,0,0,0,0,0,Q(x,20*wts[l]),Q(y,20*wts[l])))
for l in wts:
    addchange(l,-1,(3,1,1,0,0),1,-1,-1)
    for c in A:
        addchange(l,c,(3,1,0,0,0),-1,1,0)
        addchange(l,c,(3,0,1,0,0),0,0,1)
def parse(layer,nxt):
    rows=[]; transitions=[]
    for l,row in enumerate(layer):
        a={}
        assert len(row['read'])==5
        for c,r in enumerate([row['skip']]+row['read'],-1):
            for ix,z in r.items():
                assert Q(z)>0 and 0<=int(ix)<len(H)
                a[c,old(H[int(ix)],c)]=scalar(Q(z))
        if nxt:
            branches=[]
            assert len(row['next_read'])==5
            for r in [row['next_skip']]+row['next_read']:
                b={int(k):Q(z) for k,z in r.items()}
                assert all(0<=j<nxt and z>0 for j,z in b.items())
                branches.append(b)
            transitions.append(branches)
        rows.append(a)
    if not nxt:
        for (l,c,v),inc in delta.items():rows[l][c,v]=plus(rows[l].get((c,v),zero),inc)
    den=lcm(*(x.denominator for r in rows for v in r.values() for x in v),
            *(x.denominator for tr in transitions for row in tr for x in row.values()))
    def sc(x):
        assert (x*den).denominator==1
        return int(x*den)
    laws=[]; opt=[]; moves=[]; freq=Counter(); scores={}
    for l,r in enumerate(rows):
        law={k:tuple(map(sc,v)) for k,v in r.items() if any(v)}
        laws.append(law)
        assert all(low(v)>=0 and high(v)<=den for v in law.values())
        skip=vecsum(v for (c,h),v in law.items() if c<0)
        for c in A:
            assert plus(skip,vecsum(v for (i,h),v in law.items() if i==c))==scalar(den)
        if nxt:
            tr=[{i:sc(t) for i,t in b.items()} for b in transitions[l]]
            assert scalar(sum(tr[0].values()))==skip
            assert all(sum(b.values())+skip[0]==den for b in tr[1:])
            moves.append(tr)
        else:
            obs=defaultdict(lambda:zero)
            for (a,h),v in law.items():
                if a<0:
                    for c in A:obs[c,h]=plus(obs[c,h],v)
                else:
                    k=a,include(h,a)
                    obs[k]=plus(obs[k],v)
            for j in range(2):
                start=1+j*3
                def chord(v,a,b):
                    w=(*v[start:start+3],0)
                    return abs(w[a]-w[b])
                scores[l,j]=max(Q(sum(chord(v,a,b) for (i,h),v in obs.items() if i==c),2*den)
                                for a,b in combinations(range(4),2) for c in A)
            if l in wts:
                assert not scores[l,0]
                seen={h:(Q(v[7],den),Q(v[8],den)) for (a,h),v in obs.items() if a==0 and any(v[7:])}
                k=Q(1,20*wts[l])
                assert seen=={(4,1,0,0,0):(k,0),(4,0,1,0,0):(0,k),(3,1,1,0,0):(-k,-k)}
            else:assert all(not any(v[7:]) for v in obs.values())
        best=zero
        for h in V:
            vals=tuple(law.get((i,h),zero) for i in A)
            # If one coefficient vector is <= all the others everywhere, it
            # realizes the minimum throughout. The number of minimizers is
            # exactly the multiplicity of the minimal vector in this basis.
            g=min(vals,key=lambda v:sum(v[:7])+3*v[0])
            assert all(low(plus(z,g,-1))>=0 for z in vals)
            freq[vals.count(g)]+=1
            best=plus(best,g)
        opt.append(best)
        assert low(plus(plus(scalar(den),skip,-1),best,-1))>=0
    print('layer',len(rows),'scale',den,'multiplicities of simultaneous minimizers',dict(sorted(freq.items())))
    if not nxt:
        assert sum(freq.values())==188*70
        Pset,Qset=[{l for l in range(188) if scores[l,j]} for j in range(2)]
        print('p',sorted(Pset),'q',sorted(Qset),'common',Pset&Qset)
        assert (len(Pset),len(Qset),len(Pset|Qset),Pset&Qset)==(14,8,21,{168})
        assert wts.keys()<=Qset-Pset
        assert max(scores[i,0]+scores[i,1] for i in range(188))==scores[170,0]==Q(1,7)
        assert max(scores[i,1] for i in range(188))==scores[167,1]==Q(9,212)
        assert max(scores[i,1] for i in wts)==Q(1,36)
        bound=max(scores[i,1]+Q(6,20*abs(d)) for i,d in wts.items())
        assert bound<Q(9,212)
        print('affine part separate maxima',scores[170,0],scores[167,1],'new changed-label combined bound',bound)
    return den,laws,opt,moves
def hyper(z,h):return prod(comb(n,k) for n,k in zip(z,h))
@cache
def forced(z):
    # choose either five old positions or four old positions plus the last
    f=min(prod(z[:i]+z[i+1:]) for i in A)
    old4={h:n for h in V if (n:=hyper(z,h))}
    num={(-1,h):n for h in H if (n:=hyper(z,h)+f*(min(h)==1))}
    for c in A:
        for h,n in old4.items():
            n-=f*(min(include(h,c))==1)
            if n:num[c,h]=n
    return num,comb(sum(z)+1,5),comb(sum(z),4)-5*f
def profile(h):
    z=hist(h[:6])
    b=h[6]
    if min(z):
        k=z.index(2)
        if k==0:return scalar(68 if not b else 12)
        return scalar(16*(1+int(h[5] in (0,k)))) if b==k else zero
    if z.count(0)!=1 or z[0]<2:return zero
    i=z.index(0)
    def f(j,k):return z[0]*(4*int(i==j)+(8+int(i==k) if b==0 else Q(7,2) if b==i else 4))
    return (f(4,4),*(f(j,4)-f(4,4) for j in (1,2,3)),*(f(4,k)-f(4,4) for k in (1,2,3)),0,0)
histories={w:({l:1},letters[w]) for l,w in enumerate(sorted(letters))}
prior=1
for t,(layer,nxt) in enumerate(zip(cap['layers'],(179,188,0))):
    den,laws,opt,moves=parse(layer,nxt)
    next_histories={}; reached=set(); avg=zero; peak=0; invisible=Counter()
    for h,(dist,mult) in histories.items():
        assert sum(dist.values())==prior and min(dist.values())>0
        reached.update(dist)
        agg=defaultdict(lambda:zero); paid=zero
        for l,u in dist.items():
            paid=plus(paid,opt[l],u)
            for k,v in laws[l].items():agg[k]=plus(agg[k],v,u)
        truth,div,best=forced(hist(h))
        mass=den*prior
        assert not mass%div
        assert agg=={k:scalar((mass//div)*n) for k,n in truth.items()},h
        gap=plus(scalar(best*(mass//div)),paid,-1)
        if nxt:
            assert gap==zero
            for a in A:
                new=Counter()
                for l,u in dist.items():
                    r=moves[l]
                    for b in (r[0],r[1+a]):
                        for i,j in b.items():new[i]+=u*j
                next_histories[h+(a,)]=(dict(new),mult)
        else:
            assert plus(zero,gap,1008)==plus(zero,profile(h),mass),h
            assert low(gap)>=0
            avg=plus(avg,gap,mult)
            peak=max(peak,high(gap))
            if h==(0,0,1,2,3,4,0):assert Q(low(gap),mass)==Q(17,252)
            k={Q(12,prior)*(Q(dist.get(i,0),d)-Q(dist.get(i+1,0),540))
               for i,d in ((167,212),(172,324),(177,324),(182,324))}
            assert len(k)==1
            invisible[next(iter(k))]+=1
    assert len(reached)==len(layer)
    total=sum(mult for dist,mult in histories.values())
    assert total==5**(5+t)
    print('stop',t+6,'prefix groups',len(histories),'words with last input',5*total,'states',len(reached),'laws and profile OK')
    if not nxt:
        assert not any(avg[1:]) and Q(avg[0],mass*total)==Q(48,15625) and Q(peak,mass)==Q(17,252)
        assert invisible=={0:3145,Q(1,504):5}
        print('mean',Q(avg[0],mass*total),'peak',Q(peak,mass),'joint invisible scalar',invisible)
    histories=next_histories;prior*=den
print('PASS independent affine-identity check')
