"""Audit raw tables from the JSON cap. No project imports, no project executables.
From unrestricted: python3 -IBS ref-bits/recheck.py
"""
import gzip, json, os, sys, time, hashlib
from pathlib import Path
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from collections import Counter, defaultdict
start=time.process_time()
assert __debug__
print('host',__import__('platform').system(),__import__('platform').release(),__import__('platform').machine(),sys.version.splitlines()[0],'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
src=Path('confined188/cap.json.gz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702'
print('sha script',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
def unique(pairs):
    x=dict(pairs)
    assert len(x)==len(pairs)
    return x
m,params=json.loads(gzip.decompress(src),object_pairs_hook=unique)
A=range(5)
I=range(1,5)
Y=list(combinations_with_replacement(A,5))
def old(y,c):
    v=list(y)
    v.remove(c)
    return tuple(v)
def key(s):return tuple(map(int,s))
def T(j):return (0,0,0,j)
def S(i,j):return (0,0,0,*sorted(set(I)-{i,j}))
def e(i):return 162+5*i
def w(i):return 212 if i==1 else 324
pairlabels=[e(i)+k for i in I for k in (0,1)]
M0,M1,M2=m['layers']
assert [len(x)for x in m['layers']]==[126,179,188]
base=[]
for row in M2:
    v={(-1,Y[int(y)]):Q(z) for y,z in row['skip'].items()}
    v.update({(a,old(Y[int(y)],a)):Q(z)for a in A for y,z in row['read'][a].items()})
    base.append(v)
dv={}
for st,l,a,y,*d in params:
    assert st==1
    k=(a,Y[y] if a<0 else old(Y[y],a))
    assert k in base[l] and (l,k)not in dv
    dv[l,k]=tuple(map(Q,d))
    assert len(d)==8 and sum(dv[l,k][:4])==sum(dv[l,k][4:])==0
@cache
def raw(l,p,q):
    r=base[l].copy()
    for k in r:
        if (l,k)in dv:
            d=dv[l,k]
            r[k]+=d[p-1]+d[q+3]
    return r
def clean(r):return {k:v for k,v in r.items()if v}
def signature(v):
    assert min(v.values())>=0
    out=[]
    olds=set()
    for a in A:
        z=Counter()
        for (c,y),val in v.items():
            if c==-1:z[y]+=val
            elif c==a:
                z[tuple(sorted((*y,a)))]+=val
                olds.add(y)
        assert sum(z.values())==1
        out.append(clean(z))
    for y in set().union(*out):
        assert min(z.get(y,0)for z in out)==v.get((-1,y),0)
    # Store actual minima by old part, separately from raw skip and read.
    ext=v.copy()
    ext.update({(-2,y):min(v.get((a,y),0)for a in A)for y in olds})
    return ext,out
def dist(v,w):
    return sum(abs(v.get(k,0)-w.get(k,0))for k in v.keys()|w.keys())/2
def tv(v,w):return max(dist(x,y)for x,y in zip(v,w))
def diff(v,w):return clean({k:v.get(k,0)-w.get(k,0)for k in v.keys()|w.keys()})
def difference(v,w):
    return [diff(a,b)for a,b in zip(v,w)]
def minimizers(v):
    return {y:{a for a in A if v.get((a,y),0)==mval}for (c,y),mval in v.items()if c==-2}
def intersect(acc,l,sig):
    for y,vals in minimizers(sig).items():
        if (l,y)not in acc:acc[l,y]=set(A)
        acc[l,y]&=vals
        assert acc[l,y]
def trans(row,a):
    c=Counter({int(k):Q(v)for k,v in row['next_skip'].items()})
    c.update({int(k):Q(v)for k,v in row['next_read'][a].items()})
    assert sum(c.values())==1
    return c
inputs=Counter()
reach=set()
for v,a,b in product(M0,A,A):
    prob=Counter()
    for l,x in trans(v,a).items():
        for h,z in trans(M1[l],b).items():
            prob[h]+=x*z
    reach.update(prob)
    inputs[tuple(prob[h]for h in pairlabels)]+=1
assert reach==set(range(188)) and sum(inputs.values())==3150
print('effective tuples of incoming probabilities to 8 labels',len(inputs), 'out of 3150 prefix classes')
for l in pairlabels:
    incoming=[(h,c,Q(v[str(l)]))for h,row in enumerate(M1)for c,v in enumerate(row['next_read']+[row['next_skip']])if str(l)in v]
    assert len(incoming)==1 and incoming[0][1]==0
    if l==167:assert incoming==[(44,0,Q(106,369))]
    if l==172:assert incoming==[(33,0,Q(18,41))]
assert Q(106,369)*Q(206,212)==Q(103,369) and Q(106,369)*Q(6,212)==Q(1,123)
assert Q(18,41)*Q(252,324)==Q(14,41) and Q(18,41)*Q(72,324)==Q(4,41)
assert all(raw(139,p,q)=={(a,key('0234')):1 for a in A} for p,q in product(I,repeat=2))
# Equality of every history follows by linearity from a basis of the incoming rows.
rref={}
for x in inputs:
    v=list(x)
    for k in sorted(rref):
        v=[z-v[k]*u for z,u in zip(v,rref[k])]
    if any(v):
        k=next(i for i,t in enumerate(v)if t)
        rref[k]=[t/v[k]for t in v]
print('incoming rank',len(rref))
def check_changes(d):
    assert set(d)==set(pairlabels)
    for x in rref.values():
        u=Counter()
        for l,h in zip(pairlabels,x):
            if h:
                for k,v in d[l].items():u[k]+=h*v
        assert not clean(u),clean(u)
baseprep={}
obs={}
P={}
R={}
mins={}
for l in range(188):
    for p,q in product(I,repeat=2):
        a,b=signature(raw(l,p,q))
        intersect(mins,l,a)
        if l in pairlabels:baseprep[l,p,q]=a
        obs[l,p,q]=b
    P[l]=max(tv(obs[l,p,1],obs[l,r,1])for p,r in combinations(I,2))
    R[l]=max(tv(obs[l,1,q],obs[l,1,r])for q,r in combinations(I,2))
    assert P[l]+R[l]<=Q(1,7)
PS={l for l in P if P[l]}
assert len(PS)==14 and P[170]==Q(1,7) and P[168]==Q(7,270) and PS&set(pairlabels)=={168}
assert {l for l in R if R[l]}==set(pairlabels) and max(R.values())==Q(9,212)
assert obs[168,1,1]!=obs[168,3,1]
print('base p movers',sorted(PS),'q movers',pairlabels,'Lp',max(P.values()),'Lq',max(R.values()))
total={1:182,2:257,3:288,4:281}
def variables(mode,q,t):
    # t in [0,1] high, t in [-27,27] low, t in [-1/18,1/18] F+
    qv=lambda j:Q(j==q)
    u={(i,j):27+3*qv(i)+9*qv(j) for i in I for j in I if i!=j}
    s={(i,j):w(i)*raw(e(i),1,q).get((-1,S(i,j)),Q(0)) for i,j in u}
    def residual(i):
        return total[i]-sum(u[i,j]+s.get((i,j),0)for j in I if i!=j)
    if mode=='188':
        u[1,2],u[1,3],u[1,4]=37*(1-t),37*t,37*(1-t)
        s={(1,2):108*t,(1,3):108*(1-t),(1,4):37*t}
        for i in (2,3,4):
            u[i,1]=28+8*qv(1)
            s[i,1]=108-s[1,i]
            for j in (2,3,4):
                if i!=j:u[i,j]=42+12*qv(j)-u[1,j]/2
        s[2,3]=(3+125*t)/2
        s[3,2]=108-s[2,3]
        s[2,4]=residual(2)
        s[3,4]=residual(3)
        s[4,2],s[4,3]=108-s[2,4],108-s[3,4]
    elif mode=='189':
        u[2,1],u[2,3],u[2,4]=60*t,60*t,41*(1-t)
        s={(2,1):108*t,(2,3):108-79*t,(2,4):108*(1-t)}
        for i in (1,3,4):
            u[i,2]=28+8*qv(2)+(10 if i!=1 else -20)*(1-t)
            s[i,2]=108-s[2,i]
            for j in (1,3,4):
                if i!=j:u[i,j]=42+12*qv(j)-u[2,j]/2
        u[1,3]-=10*(1-t)
        u[4,3]+=10*(1-t)
        s[1,3],s[3,1]=Q(),Q(108)
        s[1,4],s[3,4]=residual(1),residual(3)
        s[4,1],s[4,3]=108-s[1,4],108-s[3,4]
    elif mode=='low':
        for i,j in product((1,2),(3,4)):u[i,j]+=(-1)**(i+j)*t
    elif mode=='F+':
        for i,j in product((3,4),(1,2)):u[i,j]+=(-1)**(i+j)*324*t
    else:assert mode=='F0' and t==0
    assert all(residual(i)==0 for i in I)
    assert all(0<=u[i,j]<=60+12*qv(j) and 0<=s[i,j]<=108 and s[i,j]+s[j,i]==108 for i,j in u)
    assert all(sum(u[i,j]for i in I if i!=j)==84+24*qv(j)for j in I)
    return u,s
def residual(i,j,c,q):
    d=c or 1
    return 0 if i==d else 12*(1-(j==q)-(i==q and d==j))
# Verify raw formula and complementary vector directly on cap, before replacing values.
for p,q in product(I,repeat=2):
    u,s=variables('F0',q,0)
    for i,j in u:
        l=e(i)
        assert w(i)*raw(l,p,q).get((-1,S(i,j)),0)==s[i,j]
        assert 540*raw(l+1,p,q).get((-1,S(i,j)),0)==108-s[i,j]
        for c in A:
            a=u[i,j]+residual(i,j,c,q)
            assert w(i)*raw(l,p,q).get((c,T(j)),0)==a and 540*raw(l+1,p,q).get((c,T(j)),0)==72-a
        assert max(residual(i,j,c,q) for c in A)==12*(q!=j)
        assert min(residual(i,j,c,q) for c in A)==0
        assert sum(residual(i,b,j,q)for b in I if b!=i)==24
print('raw u,s,R and complements PASS')
def hidden(mode):
    if mode=='188':return (2,3),(1,4),Q(324,1000)
    if mode=='189' or mode=='low':return (3,4),(1,2),Q(324,1000)
    if mode=='F+':return (1,2),(3,4),Q(12,4000)
    if mode=='F0':return (3,4),(1,2),Q(324,4000)
def split(mode):
    if mode=='188':return 167,206,6,raw(139,1,1)
    if mode=='189':
        x={(-1,key('00014')):Q(29,72)}
        for c in A:x[c,key('0134')],x[c,key('0013')]=Q(30,72),Q(13,72)
        return 172,252,72,x
    return -1,None,None,None
def build(mode,p,q,t,z):
    u,s=variables(mode,q,t)
    (i1,i2),(j1,j2),amp=hidden(mode)
    for i,j in product((i1,i2),(j1,j2)):u[i,j]+=amp*z*(1 if ((i==i1)==(j==j1))else -1)
    alt={l:raw(l,p,q).copy()for l in pairlabels}
    for i,j in u:
        l=e(i)
        alt[l][-1,S(i,j)],alt[l+1][-1,S(i,j)]=s[i,j]/w(i),(108-s[i,j])/540
        for c in A:
            a=u[i,j]+residual(i,j,c,q)
            alt[l][c,T(j)],alt[l+1][c,T(j)]=a/w(i),(72-a)/540
    l,r,b,st=split(mode)
    if st:
        alt[l]={k:((r+b)*alt[l].get(k,0)-b*st.get(k,0))/r for k in alt[l].keys()|st.keys()}
    return alt
print('all raw probabilities and actual prepared mass compared before/after, including split branches')
for mode,ts in [('188',(0,1)),('189',(0,1)),('low',(-27,27,0)),('F0',(0,)),('F+',(-Q(1,18),Q(1,18),0))]:
    ts=tuple(map(Q,ts))
    cut,rest,portion,static=split(mode)
    mins={}
    if static:prepar,statobs=signature(static)
    laws={}
    margin=Q(1000)
    seen=0
    for p,q,t,z in product(I,I,ts,(-1,0,1)):
        rows=build(mode,p,q,t,z)
        delta={}
        for l,row in rows.items():
            sums,y=signature(row)
            intersect(mins,l,sums)
            laws[l,p,q,t,z]=y
            if l==cut:
                sums={k:(rest*sums.get(k,0)+portion*prepar.get(k,0))/(rest+portion)for k in sums.keys()|prepar.keys()}
            delta[l]=diff(sums,baseprep[l,p,q])
        check_changes(delta)
        seen+=1
        if z==0:
            ai,aj,_=hidden(mode)
            margin=min(margin,min((w(i)if off==0 else 540)*rows[e(i)+off][c,T(j)] for i,j,c,off in product(ai,aj,A,(0,1))))
    hidx={e(i)+off for i in hidden(mode)[0]for off in (0,1)}
    for q,t in product(I,ts):
        assert all(difference(laws[l,1,q,t,0],laws[l,p,q,t,0])==difference(obs[l,1,q],obs[l,p,q])for l,p in product(pairlabels,I))
        for z in (-1,1):
            movers={l for l in pairlabels if laws[l,1,q,t,0]!=laws[l,2,q,t,z] or laws[l,1,q,t,0]!=laws[l,3,q,t,0]}
            assert movers==hidx|{168}
    assert margin>0
    print(mode,seen,'corner checks PASS, minimum hidden margin',margin,'scaled units; p price outside',len(PS|hidx))
    if mode in ('188','189'):
        sel=1 if mode=='188' else 2
        qs=[];tt=[]
        x=Q(1,7)if sel==1 else Q(1,3)
        for i in I:
            den=rest if i==sel else w(i)
            l=e(i)
            aq=den*max(tv(laws[l,1,q,0,0],laws[l,1,r,0,0])for q,r in combinations(I,2))
            at=den*tv(laws[l,1,1,0,0],laws[l,1,1,1,0])
            qs.append(aq);tt.append(at)
            for off in (0,1):
                scale=den if not off else 540
                k=1 if not off else -1
                for p,q,t,z in product(I,I,(0,1),(-1,0,1)):
                    for j,r,axis in [(1,t,0),(q,0,1)]:
                        dv1=difference(laws[l+off,p,q,t,z],laws[l+off,p,j,r,z])
                        dv0=difference(laws[l,1,q,t,0],laws[l,1,j,r,0])
                        assert all({y:v*scale for y,v in a.items()}=={y:v*den*k for y,v in b.items()} for a,b in zip(dv1,dv0))
                slope=at*rest/scale/(rest-24)
                atx=(aq+at*(rest*x-12)/(rest-24))/scale+P[l+off]+Q(2,1000)*(l in hidx)
                if i==sel and not off:assert atx==x and slope==1
                else:assert atx<x and slope<1,(mode,i,off,atx,slope)
        assert qs==[12,12,12,24]
        assert tt==([182,Q(253,2),145,101]if sel==1 else [128,228,Q(199,2),Q(335,2)])
        assert margin>=(18 if sel==1 else 12)
        print(mode,'q fixed t:',*qs,'t fixed q:',*tt)
        c,r=(4,2)if sel==1 else (0,4)
        da=diff(laws[cut,1,r,0,0][c],laws[cut,1,3,0,0][c])
        db=diff(laws[cut,1,1,1,0][c],laws[cut,1,1,0,0][c])
        assert all(da[k]*db[k]>0 for k in da) and sum(abs(v)for v in da.values())*rest==24 and sum(abs(v)for v in db.values())*rest==2*(rest-24)
        for v in (da,db):
            print('witness',cut,c,{' ' .join(map(str,k)):str(v[k]*rest)for k in sorted(v)})
    if mode=='low':
        assert margin>=27
        assert tv(laws[167,1,3,27,0],laws[167,1,4,-27,0])==Q(63,212)
        assert Q(7,270)+Q(212,7*540)<Q(1,7)
    if mode=='F+':
        assert tv(laws[177,1,3,Q(1,18),0],laws[177,1,1,0,0])==Q(1,36)+Q(1,18)
        assert Q(7,270)+Q(1,60)+Q(2,4000)<Q(1,7)
        assert Q(1,36)+Q(1,4000)<Q(9,212)
print('PASS CPU seconds',round(time.process_time()-start,2))
