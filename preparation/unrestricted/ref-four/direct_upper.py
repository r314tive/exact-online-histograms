"""Audit two dictionaries directly from the JSON data and the formulas in the two texts."""
from pathlib import Path
from fractions import Fraction as Q
import os,sys,json,gzip,platform
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod, lcm
from hashlib import sha256
assert __debug__ and sys.flags.isolated
U=Path(__file__).resolve().parents[1]
A=range(5)
I=range(1,5)
Y=list(combinations_with_replacement(A,5))
Yid={y:i for i,y in enumerate(Y)}
basis=[tuple(Q(i==j) for j in I) for i in I]
mean=(Q(1,4),)*4
E=list(permutations(range(4),2))
Lp,Lq=Q(11,20),Q(9,386)
def hidx(y):return Yid[tuple(sorted(y))]
@lru_cache(None)
def chop(y,c):
    v=list(Y[y]);v.remove(c);return tuple(v)
def unique(pairs):
    out=dict(pairs)
    assert len(out)==len(pairs)
    return out
def load(name,sha):
    raw=(U/name).read_bytes()
    assert sha256(raw).hexdigest()==sha
    return json.loads(gzip.decompress(raw),object_pairs_hook=unique)
def vals(d,n):
    out={int(y):Q(x) for y,x in d.items()}
    assert len(out)==len(d)and all(0<=y<n and x>0 for y,x in out.items())
    return out
def add(a,b,m=Q(1)):
    for y,x in b.items():
        a[y]=a.get(y,0)+x*m
        if not a[y]:del a[y]
    return a
def emit(r,transition=None):
    assert len(r['read'])==5
    a=[vals(x,126) for x in [r['skip']]+r['read']]
    for c in A:
        assert sum(a[0].values())+sum(a[c+1].values())==1
        assert all(c in Y[y]for y in a[c+1])
    if not transition:return a
    assert len(r['next_read'])==5
    b=[vals(x,transition)for x in [r['next_skip']]+r['next_read']]
    assert all(sum(x.values())==sum(y.values())for x,y in zip(a,b,strict=True))
    return a,[add(dict(b[0]),b[1+c])for c in A]
def prep(r):
    rd=[{chop(y,c):x for y,x in r[c+1].items()}for c in A]
    return {v:min(rr[v]for rr in rd)for v in set.intersection(*(set(rr)for rr in rd))}
def observed(r):
    return [add(dict(r[0]),a) for a in r[1:]]
@lru_cache(None)
def truth(h):
    den=comb(len(h)+1,5)
    laws=[]
    for c in A:
        m=Counter(hidx(y) for y in combinations((*h,c),5))
        laws.append({y:Q(t,den)for y,t in m.items()})
    skip={y:min(r[y]for r in laws) for y in set.intersection(*(set(r)for r in laws))}
    raw=[skip]+[add(r,skip,-1) for r in laws]
    assert all(x>0 and c in Y[y]for c,r in enumerate(raw[1:]) for y,x in r.items())
    return raw,sum(prep(raw).values())
def aggregate(t,rows):
    z=[{}for _ in range(6)]
    for k,x in t.items():
        for r,v in zip(z,rows[k],strict=True):add(r,v,x)
    return z
def push(t,rows,c):
    out={}
    for k,x in t.items():add(out,rows[k][c],x)
    return out
def fee(h,b,p,q):
    if len(set(h))==5:
        r=next(i for i in A if h.count(i)==2)
        if r==0:return Q(68,3)if not b else Q(4)
        if b!=r:return Q()
        return Q(32 if len(set(h[:5]))==5 or h[-1]==0 else 16,3)
    if len(set(h))==4 and h.count(0)>=2:
        i=next(i for i in I if i not in h)
        return Q(h.count(0),3)*(4*p[i-1]+(8+q[i-1]if not b else Q(7,2)if b==i else 4))
    return Q()
def history(doc):
    assert doc['k']==5
    a,b,c=doc['layers']
    assert [len(a),len(b),len(c)]==[126,179,188]
    assert a==orig['layers'][0]
    r6,t6=zip(*(emit(r,179)for r in a))
    r7,t7=zip(*(emit(r,188)for r in b))
    p7=[sum(prep(v).values())for v in r7]
    T={}
    seen6=set();seen7=set()
    for i,h in enumerate(Y):
        assert r6[i]==truth(h)[0]
        for x in A:
            mu=t6[i][x];seen6.update(mu)
            w=h+(x,)
            law,val=truth(tuple(sorted(w)))
            assert aggregate(mu,r7)==law and sum(d*p7[l]for l,d in mu.items())==val
            for y in A:
                u=push(mu,t7,y);seen7.update(u)
                key=tuple(sorted(u.items()))
                T.setdefault(key,[]).append((w,y))
    assert seen6==set(range(179))and seen7==set(range(188))
    assert sum(map(len,T.values()))==3150
    print('PASS 6,7 exact laws and common minimum reads, earlier deficit zero. Unique terminal distributions',len(T))
    return T
def vec(f,i):
    a=166+5*(i-1)
    if f=='K':return {a+1:Q(6,193)if i==1 else Q(2,65),a+2:-Q(1,45)}
    if f=='H'and i==1:return {166:-Q(1,24),168:-Q(1,45),186:Q(1,2)}
    return {a:-Q(1,24),a+3:Q(1,45),a+4:Q(3,10)if i==1 else Q(1,5)}
def direction(h=0,k=0):
    d=defaultdict(Counter)
    def term(f,i,j,v,mode=-2):
        for l,x in add(vec(f,i),vec(f,j),-1).items():
            for c in (A if mode==-2 else [mode]):
                d[l][c+1,hidx(v if c==-1 else (*v,c))]+=x/1000
    def cycle(v,b=-2):
        for i,j in zip(v,v[1:]+v[:1],strict=True):
            term('H'if b==-2 else 'G',i,j,(0,0,*sorted(set(I)-{i,j})),b)
    if h in [9,11,14]:cycle([1,2,3])
    if h==12:cycle([1,2,3,4])
    if h in [10,13,14]:cycle([1,3,4],2)
    if h==11:cycle([1,2,3],4)
    if h==13:cycle([1,2,4],3)
    def T(i):return (0,0,0,i)
    if k==3:
        term('K',1,2,T(3),0)
        term('K',2,1,T(4),0)
    if k in [4,6]:
        for j in ([3]if k==4 else [3,4]):
            term('K',2,j,T(1))
            term('K',j,2,T(7-j))
    if k in [5,7]:
        for j in ([2]if k==5 else [2,3]):
            term('K',4,1,(0,0,0,2,3),-1)
            term('K',j,4,T(1))
            term('K',1,j,T(4))
    return {l:{k:x for k,x in z.items()if x}for l,z in d.items()}
def evalraw(base,axes,p,q,df,cut=Q()):
    rows=[[dict(v)for v in r]for r in base]
    u=p[1:]+q[1:]
    for l,a,y,v in axes:
        add(rows[l][a],{y:sum(x*z for x,z in zip(v,u,strict=True))})
    gain=min(p)*max(Q(),q[0]-cut)
    for l,z in df.items():
        for (c,y),x in z.items():add(rows[l][c],{y:gain*x})
    for l,r in enumerate(rows):
        assert all(x>0 for row in r for x in row.values())
        assert all(sum(r[c+1].values())+sum(r[0].values())==1 for c in A)
        assert not set.intersection(*(set(row)for row in r[1:]))
        for c in A:assert all(c in Y[y]for y in r[1+c])
    return rows
def audit(data,pairs,aug):
    doc,raw=data
    T=history(doc)
    base=list(map(emit,doc['layers'][2]))
    if aug:
        axes=[(l,c+1,y,tuple(map(Q,v)))for l,c,y,*v in raw]
    else:
        axes=[]
        for layer,l,c,y,*v in raw:
            assert layer==1
            g=list(map(Q,v))
            add(base[l][c+1],{y:g[0]+g[4]})
            axes.append((l,c+1,y,tuple(g[j]-g[j//4*4]for j in range(8)if j%4)))
    assert all(166<=l<=186 and 0<=a<6 and 0<=y<126 and len(v)==6 for l,a,y,v in axes)
    dirs=[direction(*s)for s in pairs]
    movers=set(range(166,187))
    assert all(set(d)<=movers for d in dirs)
    cases=[(p,q,{})for p,q in product(basis,basis)]+[(mean,basis[0],d)for d in dirs]
    if not aug:cases.extend((mean,basis[0],d)for d in (dirs[pairs.index((14,0))],dirs[pairs.index((14,7))]))
    machines=[]
    for t,(p,q,d) in enumerate(cases):
        cut=Q(1,2)if t>=16+len(dirs)else Q()
        r=evalraw(base,axes,p,q,d,cut)
        machines.append(r)
    for l in movers:
        possible={}
        for m in machines:
            r=m[l]
            pr=prep(r)
            for c in A:
                for y,x in r[c+1].items():
                    v=chop(y,c)
                    if x>pr.get(v,0):possible.setdefault(v,set(A)).discard(c)
        assert all(possible.values())
    print('PASS common minimizing letters, all',len(machines),'rational decoders')
    for t,((p,q,d),r) in enumerate(zip(cases,machines,strict=True)):
        pv=[sum(prep(row).values()) for row in r]
        total=Q(); peak=Q()
        for key,z in T.items():
            weights=dict(key)
            raw=aggregate(weights,r)
            giv=sum(x*pv[l]for l,x in key)
            for w,y in z:
                exact,upper=truth(tuple(sorted((*w,y))))
                assert raw==exact,(w,y)
                assert 336*(upper-giv)==fee(w,y,p,q),(w,y)
                total+= (upper-giv)*(factorial(5)//prod(factorial(w[:5].count(i))for i in A))
                peak=max(peak,upper-giv)
        assert total/5**7==Q(48,15625)and peak==Q(17,252)
    print('PASS exact 8th-step laws, minimum reads, all prescribed deficits, peak 17/252, mean 48/15625')
    obs=[{l:observed(r[l])for l in movers}for r in machines]
    slopes(obs,movers,pairs)
def slopes(obs,movers,pairs):
    def norm(v):
        assert sum(v)==0
        return sum(map(abs,v))//2
    for num,(h,k) in enumerate(pairs):
        z=obs[16+num]
        p0=set();q0=set();ps=set();qs=set()
        L=[Q(0)]*3
        for l in movers:
            for c in A:
                anchor=obs[0][l][c]
                dx=[add(dict(obs[4*i][l][c]),anchor,-1)for i in range(4)]
                dy=[add(dict(obs[j][l][c]),anchor,-1)for j in range(4)]
                v=add(dict(z[l][c]),anchor,-1)
                for t in dx:add(v,t,-Q(1,4))
                coords=set().union(*(r.keys()for r in dx+dy+[v]))
                den=lcm(*(x.denominator for r in dx+dy+[v] for x in r.values()))
                def array(row):return tuple(int(row.get(y,0)*den)for y in coords)
                X=list(map(array,dx));Y0=list(map(array,dy));W=array(v)
                if any(dx):p0.add(l)
                if any(dy):q0.add(l)
                if any(dx)or v:ps.add(l)
                if any(dy)or v:qs.add(l)
                # Independent derivative envelope, including arbitrary cut levels.
                P={tuple(a-b+4*t*w for a,b,w in zip(X[i],X[j],W,strict=True))for i,j in E for t in (-1,0,1)}
                R={tuple(a-b+t*w for a,b,w in zip(Y0[i],Y0[j],W,strict=True))for i,j in E for t in (0,(i==0)-(j==0))}
                A0=max(map(norm,P));A1=max(map(norm,R))
                B=max(norm(tuple(a+b for a,b in zip(u,v,strict=True)))for u,v in product(P,R))
                L=[max(t,Q(x,den))for t,x in zip(L,[A0,A1,B],strict=True)]
        assert len(p0)==14 and len(q0)==8 and p0&q0=={168}
        assert ps|qs==movers and len(ps&qs)==h+k and (bool(k)or ps==p0)
        assert len(ps)==14+k and len(qs)==7+h and len(qs&p0)==h
        assert tuple(L)==(Lp,Lq,Lp),L
        print('PASS',h,k,'active',len(ps),len(qs),'shared',*sorted(ps&qs))
        if (h,k)==(1,3):
            for l in sorted(ps&qs):
                dif=list()
                for c in A:
                    now=z[l][c];old=obs[16][l][c]
                    for y,x in add(dict(now),old,-1).items():dif.append((c,''.join(map(str,Y[y])),str(x)))
                print('delta',l,dif)
        if (h,k) in [(14,0),(14,7)]:
            psel={l for l in movers if z[l]!=obs[0][l]}
            qsel={l for l in movers if any(add(dict(z[l][c]),{y:sum(obs[4*i+1][l][c].get(y,0)for i in range(4))/4 for y in set.union(*(set(obs[4*i+1][l][c])for i in range(4)))},-1)for c in A)}
            assert psel==ps and qsel==qs
    for l,c,y,d,e,v in [(170,2,'00234',0,8,Lp),(167,1,'00012',1,2,Lq)]:
        k=hidx(tuple(map(int,y)))
        assert abs(obs[d][l][c].get(k,0)-obs[e][l][c].get(k,0))==v
    print('PASS lower witnesses at ordinary corners')
if __name__=='__main__':
    print(sys.version,platform.platform(),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    data=(U.parent/'exact/data/machine179.json').read_bytes()
    assert sha256(data).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    orig=json.loads(data,object_pairs_hook=unique)
    new=load('ref-displaced/spectrum/spectrum188.json.gz','05eb80ef0a9fb471426935af830ced0c0a022d90984fed901521a0849695249c')
    old=load('stop-seven/split-16-3.json.gz','de2ee37364102e7eb47aba9e648e2eeeff79fc9a08133b19ad2f0ddb75afe6d9')
    print('NEW')
    audit(new,list(product([1,9,10,11,12,13,14],[0,3,4,5,6,7])),True)
    print('OLD')
    audit(old,list(product([1,9,10,11,12,13,14],[0,4,5,6,7])),False)
