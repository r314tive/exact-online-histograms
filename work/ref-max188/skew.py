"""Independent, rational vertex certificate using skewbase without changes to the first two decoders.
Only the local replay module and the two input tables are read.
All weights are in 12 times the units of displaced.tex.
The argument k can be set to zero for a larger high-degree endpoint.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('replay.py'))).items()if not k.startswith('__')})
from itertools import permutations
d=Path(__file__).resolve().parent
letters=(1,2,3,4)
A0=range(5)
others=(1,3,4)
UV=[{k:Q(j==k)for k in letters}for j in letters]
E={1:167,2:172,3:177,4:182}
wt={1:212,2:324,3:324,4:324}
pairs=[(i,o) for i in letters for o in [0,1]]
weights={E[i]+o:(540 if o else wt[i])for i,o in pairs}
def S(i,j):return '000'+''.join(str(l)for l in letters if l not in (i,j))
def T(j):return '000'+str(j)
def show(z):return tuple(map(str,z))
def old(v,t):return ''.join(sorted(v+str(t)))
layers=affine_document(d/'skewbase.json.gz')
def extract(l,scale0):
    out=layers[2][l][0]
    plan=prepare(out)
    comp={(-2,v):scale(scale0,a) for v,a in plan.items()}
    for y,a in out[0].items():
        comp[-1,y]=scale(scale0,a)
    for j,row in enumerate(out[1:]):
        for y,a in row.items():
            v=y.replace(str(j),'',1)
            rem=diff(a,plan.get(v,Z))
            if rem!=Z:comp[j,v]=scale(scale0,rem)
    return comp
comp={l:extract(l,m)for l,m in weights.items()}
extras={l:extract(l,1)for l in (7,8,127,137)}
@lru_cache(None)
def original(l,p,q):
    return Counter({j:dot(a,p,q) for j,a in comp[l].items()})
def params(r,k):
    r,k=Q(r),Q(k)
    h=(22-r-k)/4
    v=26+h+4*k
    return h,v,60-k,60-h,120-h-k+r,134+h+k
def points():
    for q,r in product(UV,[Q(0),Q(12)]):
        for k in (Q(0),(26+r)/15):
            h,v,C,L,M,T0=params(r,k)
            l1=C+12*q[3]
            l2=L+12*q[4]
            for a,b in sorted({(x,y)for x in [Q(),l1,M-l2,M]for y in [Q(),l2,M-l1,M]if 0<=x<=l1 and 0<=y<=l2 and x+y<=M and sum([x in (0,l1),y in (0,l2),x+y==M])>=2}):
                yield q,r,k,a,b
def assign(q,r,k,a,b,t,x=Q(),y=Q()):
    h,v,C,L,M,T0=params(r,k)
    u={(2,1):60*(1-t)+(h+k)*t,(2,3):k+a,(2,4):h+b}
    s={(2,1):108-(108-M/2)*t-(a+b)/2,(2,3):108-(108-3*h-M/2)*t-(a+b)/2,(2,4):3*k+(108-3*k)*t}
    for i,w in zip(others,(-20,0,20),strict=True):
        u[i,2]=28+8*q[2]+w*t
        s[i,2]=108-s[2,i]
        for j in others:
            if j!=i:u[i,j]=42+12*q[j]-u[2,j]/2
    s13=5+3*r/10
    s[1,3]=s13
    s[1,4]=182-s13-s[1,2]-sum(u[1,j]for j in [2,3,4])
    s[3,4]=180+s13-s[3,2]-sum(u[3,j]for j in [1,2,4])
    for (i,j),val in list(s.items()):s[j,i]=108-val
    # Centred version of the optional four-equation correction.
    for i,j,sign in [(3,4,1),(4,3,-1)]:
        u[i,1]+=sign*x/20
        u[i,2]+=sign*y/20
        s[i,j]-=sign*(x+y)/20
    return u,s
rho=Q(1,3)
flip=True
def residual(q,H,G):
    # G is the residual deficit z on ray 2, not the T3 component.
    a,b,c,d=[q[i]for i in letters]
    m=d*flip
    return {(1,2):1-b-(1-rho)*a, (1,3):1-c, (1,4):1-d-rho*a,
            (2,1):1-H, (2,3):m, (2,4):H-m,
            (3,1):H-a+G+d-m, (3,2):rho+(1-rho)*a-G, (3,4):1-H+rho*a-d+m,
            (4,1):1-a-G-d+m, (4,2):1-rho-b+G, (4,3):1-c-m}
def residualcheck():
    for q0 in letters:
        q=UV[q0-1]
        for i,j in permutations(letters,2):
            assert sum(original(l,1,q0)[0,T(j)] for l in (E[i],E[i]+1))==12*(1-q[j])
    # On ray 2: 0<=z<=rho, s<=1-rho+z, H<=1-z.
    for j in [1,2,4]:
        for s in [Q(),1-rho,Q(1)]:
            q={i:s*(i==j)+(1-s)*(i==3)for i in letters}
            pairs0={1:[(s,Q()),(Q(1),Q())],2:[(H,G) for G in [max(Q(),s+rho-1),rho]for H in [Q(),1-G]],4:[(s*flip,Q()),(1-s+flip*s,Q())]}
            for H,G in pairs0[j]:
                f=residual(q,H,G)
                for i,u in permutations(letters,2):
                    assert 0<=f[i,u]<=1-q[u],(q,H,G,f,i,u)
                assert [sum(f[i,u]for u in letters if u!=i)for i in letters]==[2,1,1+rho,2-rho]
                assert all(sum(f[i,u]for i in letters if u!=i)==2*(1-q[u])for u in letters)
def split(r,k):
    h,v,*_=params(r,k)
    return {137:Q(12),127:38-v,7:5*k,8:5*h}
def changes(q0,r,k,a,b,t,H,G,x=Q(),y=Q()):
    # q0 index in 1..4. For symbolic reconstruction use affine interpolation over q.
    q=UV[q0-1]
    a,b,t,H,G,x,y,r,k=map(Q,(a,b,t,H,G,x,y,r,k))
    h,v,C,L,M,T0=params(r,k)
    u,s=assign(q,r,k,a,b,t,x,y)
    dz=residual(q,H,G)
    ds={i:Counter()for i in letters}
    for i,j in permutations(letters,2):
        seed=original(E[i],1,q0)
        ds[i][-2,T(j)]=u[i,j]-seed[-2,T(j)]
        ds[i][-1,S(i,j)]=s[i,j]-seed[-1,S(i,j)]
        ds[i][0,T(j)]=12*dz[i,j]-seed[0,T(j)]
    for i,sign in [(2,-1),(4,1)]:ds[i][-2,'0013']=sign*v*(1-t)
    assert all(not sum(row.values())for row in ds.values())
    sums=Counter()
    for row in ds.values():sums.update(row)
    assert not any(sums.values()),sums
    out={E[i]+o:(Counter({key:-val for key,val in ds[i].items()})if o else ds[i].copy()) for i,o in pairs}
    extra=split(r,k)
    assert sum(extra.values())==324-278-r
    for l,a0 in extra.items():
        for key,value in extras[l].items():
            assert not any(value[1:]) and key[0]<0
            out[172][key]-=a0*value[0]
    return out
def point(p,q0,r,k,a,b,t,H,G,x=Q(),y=Q()):
    D=changes(q0,r,k,a,b,t,H,G,x,y)
    for l,row in D.items(): row.update(original(l,p,q0))
    return D
def obs(row,c):
    out=Counter()
    for (r,v),a0 in row.items():
        if r==-1:out[v]+=a0
        elif r in (-2,c):out[old(v,c)]+=a0
    return out
def tv(delta):
    assert not sum(delta.values())
    return sum(map(abs,delta.values()),Q())/2
def sub(a,b):
    v=a.copy()
    v.subtract(b)
    return Counter({k:t for k,t in v.items()if t})
def arrivals():
    histories={y:{l:Q(1)} for l,y in enumerate(Y)}
    for step,layer in enumerate(layers[:2],6):
        new={}
        for word,prob in histories.items():
            for j,letter in enumerate(A,1):
                p=defaultdict(Q)
                for l,w in prob.items():
                    for z in [0,j]:
                        for k,v in layer[l][1][z].items():p[k]+=w*v
                new[word+letter]=dict(p)
        histories=new
    hits=0
    for hist,p in histories.items():
        co={p.get(l,Q())/wt[i]-p.get(l+1,Q())/540 for i,l in E.items()}
        assert len(co)==1,(hist,co)
        hits+=any(l in p for l in weights)
    row=layers[1][33][1][1]
    assert row[172]==Q(324,738)
    print('history coefficients before splitting',len(histories),'active',hits)
def check():
    arrivals()
    residualcheck()
    for i,l in E.items():
        for o in (0,1):
            varying=[(c,v)for (c,v),a in comp[l+o].items() if any(a[1:4])]
            if l+o==168:assert set(varying)=={(-1,'00234'),(-2,'0023'),(-2,'0024'),(-2,'0034')}
            else:assert not varying
    # All p-dependence occurs away from the raw coordinates being changed.
    for l,(out,_) in enumerate(layers[2]):
        if l in weights:continue
        assert not any(any(a[4:])for row in out for a in row.values())
    values=list(points())
    assert len(values)==68
    n=0
    support=defaultdict(set)
    qargs=set()
    umin=Q(9999);smin=Q(9999)
    for q,r,k,a,b in values:
        q0=next(i for i in letters if q[i])
        h,v,C,L,M,T0=params(r,k)
        w=278+r
        assert 0<=h and 0<=v<=38 and w+sum(split(r,k).values())==324
        for t,x,y in product([Q(),Q(1)],[Q(-1),Q(1)],[Q(-1),Q(1)]):
            H,G=q[1]+q[4]*flip,rho*q[2]
            u,s=assign(q,r,k,a,b,t,x,y)
            for i,j in permutations(letters,2):
                assert 0<=u[i,j]<=60+12*q[j] and 0<=s[i,j]<=108
                if i==3 or i==4:
                    umin=min(umin,u[i,j],60+12*q[j]-u[i,j])
                    if {i,j}=={3,4}:smin=min(smin,s[i,j],108-s[i,j])
            rows=point(1,q0,r,k,a,b,t,H,G,x,y)
            for l,row in rows.items():
                assert min(row.values())>=0,(l,q0,r,k,a,b,t,H,G,row)
                for (branch,word),val in row.items():
                    if val>0 and branch>=0:support[l,word].add(branch)
                for c in A0:
                    assert sum(obs(row,c).values())==(w if l==172 else weights[l])
            assert tuple(rows[172][0,T(i)]for i in (3,1,4))==(12*q[4]*flip,12-12*H,12*H-12*q[4]*flip)
            n+=1
    for i,j in permutations(letters,2):
        for l in (E[i],E[i]+1):support[l,T(j)].add(0)
    assert all(len(s)<5 for s in support.values())
    print('polytope',len(values),'with all extra corners',n,'common minimizing inputs',len(support),'min u34',umin,'min s34',smin,flush=True)
def derivativecheck():
    for r in [Q(),Q(12)]:
        for k in [Q(),(26+r)/15]:
            h,v,C,L,M,T0=params(r,k)
            assert T0>=128 and C>=57 and L>=Q(109,2)
            P=columns(r,k)
            bounds={}
            print('r k',r,k)
            for l in weights:
                size=[Q()]*8
                for c in A0:
                    values=[obs(x[l],c)for x in P]
                    dirs=[sub(x,values[0]) for x in values[4:]]
                    mx=max(tv(sub(x,y))for x,y in combinations(values[:4],2))
                    size=[max(u,v0)for u,v0 in zip(size,[mx,*map(tv,dirs)],strict=True)]
                    if l==172:
                        V,MA,MB,MH,MG,X,Y0=dirs
                        assert not X and not Y0 and mx<=12 and tv(V)<=T0 and max(tv(MA),tv(MB))<=1
                        if c==0:
                            assert V==Counter({'00013':T0,'00001':h+k-60,'00034':M/2-108,'00014':M/2-108+3*h})
                            assert min(map(abs,V.values()))>=33
                            assert MA==Counter({'00003':1,'00034':Q(-1,2),'00014':Q(-1,2)})
                            assert MB==Counter({'00004':1,'00034':Q(-1,2),'00014':Q(-1,2)})
                            assert MH==Counter({'00004':12,'00001':-12})
                            assert not MG and mx==12*flip
                            for i in letters:assert sub(values[i-1],values[0])==(Counter({'00003':12,'00004':-12}) if i==4 and flip else Counter())
                        else:assert not MH and not MG
                W,T1,ma,mb,HH,GG,xx,yy=size
                if l!=172:
                    bound=(Q(7,270)if l==168 else Q())+Q(1,500)+(5*W/24+T1+72*(ma+mb)+HH+GG)/weights[l]
                    bounds[l]=bound
                    assert bound<Q(17,20),(l,bound,size)
                    assert xx<=Q(1,20) and yy<=Q(1,20)
                print(l,*show(size),str(bounds.get(l,'target')))
            print('max non-target estimate',max(bounds.values()),flush=True)
def columns(r,k):
    P=[point(1,j,r,k,0,0,0,0,0)for j in letters]
    for i in (2,0,1,3,4,5,6):
        a,b,t,H,G,x,y=[Q(i==j) for j in range(7)]
        P.append(point(1,1,r,k,a,b,t,H,G,x,y))
    return P
def pslopes():
    values={}
    for l,(out,_) in enumerate(layers[2]):
        dmax=max(sum(abs(dot(a,p,1)-dot(a,pp,1)) for a in merged(out[0],out[c0+1]).values())*Q(1,2)for p,pp in combinations(range(1,5),2)for c0 in range(5))
        if dmax:values[l]=dmax
    for l,val in values.items():print(l,val)
    assert len(values)==14 and max(values.values())==values[170]==Q(1,7)
    assert values[168]==Q(7,270) and all(l not in values for l in [167,172,173,177,178,182,183])
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    replay(layers,mass=324)
    pslopes()
    for flip in [False,True]:
        print("flip",flip)
        check()
        derivativecheck()
    print('PASS CPU seconds',time.process_time())
