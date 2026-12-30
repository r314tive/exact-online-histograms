"""Finite equalities and exact slope bounds after changing residuals.
From U run nice -n 15 python3 -IBS ref-139/checkboost.py."""
import runpy, os, sys
from pathlib import Path
assert os.nice(0)>=15 and __debug__ and sys.flags.isolated
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('boost.py'))).items()if not k.startswith('__')})
for fn in ['ref-139/boost.py','ref-139/checkboost.py','ref-139/solution-A.json.gz','ref-139/blendcap.py','ref-upper-degree/replay.py','confined188/cap.json.gz']:
 print('sha256',hashlib.sha256((u0/fn).read_bytes()).hexdigest(),fn)
def change(v,w):return [diff(a,b) for a,b in zip(v,w,strict=True)]
def sumvec(mu,vec):
 ans=Counter()
 for l,x in mu.items():
    for k,y in vec[l].items():ans[k]+=x*y
 return ans
def same(v,w):
 assert v==w,diff(v,w)
def addsum(a,b):
 x=a.copy()
 x.update(b)
 return x
def resdir(v,a):
 return {k:x*a for k,x in v.items()}
def extrema(raw):
 return {k for k in set().union(*(set(row)for row in raw)) if len({a[k]for a in raw})>1}
def checkmins(vv):
 cand={}
 for raw in vv:
    for l,row in enumerate(raw):
        for c,y in row:
            if c<0:
                v=l,'s',y
                cand.setdefault(v,set(A)).intersection_update(j for j in A if row[j,y]==0)
            else:
                x=y.replace(str(c),'',1)
                v=l,'p',x
                p=[row[j,add(x,j)]for j in A]
                cand.setdefault(v,set(A)).intersection_update(j for j in A if p[j]==min(p))
 assert all(cand.values()),[v for v in cand if not cand[v]][:10]
 print('minimum inputs',len(cand),'all nonempty')
E=[167,172,177,182]
G=[168,173,178,183]
partners=E+G
for h in (F(17,4),F(0)):
 n=188+(h==0)
 d=277-h;a=241-h
 L=trans0(h)
 for prev,new in zip(sec,L,strict=True):
    assert prev['skip']==new['skip'] and prev['read']==new['read']
    for A0,B0 in zip([prev['next_skip'],*prev['next_read']],[new['next_skip'],*new['next_read']],strict=True):
        assert min(map(F,B0.values()),default=0)>=0 and sum(map(F,A0.values()))==sum(map(F,B0.values()))
 hist=set();seen=set()
 for j,c,k in product(range(126),A,A):
    nu=step({j:F(1)},first,c)
    mu0=step(nu,sec,k)
    mu1=step(nu,L,k)
    hist.add((tuple(sorted(mu0.items())),tuple(sorted(mu1.items()))));seen.update(mu1)
 assert seen==set(range(n))
 hist=[(dict(x),dict(y))for x,y in sorted(hist)]
 print('N',n,'fixed stage 7, 3150 histories',len(hist),'pairs, all reached')
 inp=next(iter(product(I,I,(0,1),(-1,0,1),(-1,0,1))))
 p,q,t,z,x=inp
 init=base(p,q);init1=recoded(p,q,t,z,h,x)
 left0=list(map(lift,init))
 right0=list(map(lift,init1))
 for m0,m1 in hist:same(sumvec(m0,left0),sumvec(m1,right0))
 print('PASS all aggregate skips, reads, actual preparation at base')
 target=set(range(166,187))
 rel=[(m0,m1)for m0,m1 in hist if (m0.keys()|m1.keys())&target]
 print('histories for variable rows',len(rel))
 archive={};motions={};edges={};boosts={}
 for p,q,t,z,x,bx in product(I,I,(0,1),(-1,0,1),(-1,0,1),(0,1)):
    if q!=1 and bx:continue
    before=base(p,q); v=recoded(p,q,t,z,h,x,bx,0)
    assert len(v)==n
    for row in v:check(row)
    for l in set(range(n))-target:assert v[l]==init1[l]
    for l in set(range(188))-target:assert before[l]==init[l]
    beforediff={l:diff(lift(before[l]),left0[l])for l in target}
    afterdiff={l:diff(lift(v[l]),right0[l])for l in target}
    for m0,m1 in rel:
        same(sumvec({l:m0[l]for l in target&m0.keys()},beforediff),sumvec({l:m1[l]for l in target&m1.keys()},afterdiff))
    if z==0 and x==0 and bx==0:archive[p,q,t]=v
    if x==0 and t==0 and q==1 and p==1 and bx==0:motions[z]=v
    if x==0 and t==0 and q==1 and p==1 and z==0:boosts[bx]=v
    if z==0 and t==0 and q==2 and p==1:edges[x]=v
 print('PASS 360 corner checks per width, including independent correction x and hidden sign')
 checkmins([recoded(p,q,t,z,h,x,bx,0)for p,q,t,z,x,bx in product(I,I,(0,1),(-1,1),(-1,1),(0,1))if q==1 or bx==0])
 for l in sorted(target):
    dp,dq,dt,du,dz,db=[F(0)]*6
    for c in A:
        V={k:observe(v[l],c)for k,v in archive.items()}
        zero=V[1,1,0]
        Tstep=diff(V[1,1,1],zero)
        bstep=diff(observe(boosts[1][l],c),observe(boosts[0][l],c))
        xstep=diff(observe(edges[1][l],c),observe(edges[0][l],c))
        zstep=diff(observe(motions[1][l],c),observe(motions[0][l],c))
        assert diff(observe(edges[0][l],c),observe(edges[-1][l],c))==xstep
        assert diff(observe(motions[0][l],c),observe(motions[-1][l],c))==zstep
        for p,q,t in archive:
            assert diff(V[p,q,t],V[p,q,0])==(Tstep if t else {})
            assert diff(V[p,q,t],V[1,q,t])==diff(V[p,1,0],zero)
            assert diff(V[p,q,t],V[p,1,t])==diff(V[1,q,0],zero)
        dp=max(dp,max(tv(V[j,1,0],V[k,1,0])for j,k in combinations(I,2)))
        dq=max(dq,max(tv(V[1,j,0],V[1,k,0])for j,k in combinations(I,2)))
        dt=max(dt,tv(Counter(Tstep),Counter()))
        # x = twice the auxiliary scalar u times 1/q_2
        db=max(db,tv(Counter(bstep),Counter()))
        du=max(du,2*tv(Counter(xstep),Counter()))
        dz=max(dz,tv(Counter(zstep),Counter()))
        if l==172 and c==0:
            r=diff(V[1,3,0],V[1,4,0])
            assert tv(Counter(r),Counter())==F(12,d)
            assert tv(Counter(Tstep),Counter())==a/d
            assert tv(Counter(xstep),Counter())==F(6,d)
            same(Counter(r),Counter(resdir(xstep,2)))
            assert tv(addsum(Counter(Tstep),r),Counter())==(a+12)/d
            assert tv(addsum(addsum(Counter(Tstep),r),bstep),Counter())==(a+24)/d
            assert tv(addsum(addsum(addsum(Counter(Tstep),r),bstep),r),Counter())==(a+36)/d
            assert diff(V[1,2,0],V[1,1,0])=={}
            assert diff(V[1,3,0],V[1,1,0])==xstep
            print('witness t' ,dict(sorted(resdir(Tstep,d).items())),'q3-q4',dict(sorted(resdir(r,d).items())))
    print(l,dp,dq,dt,du,dz,db)
    if l==170:assert dp==F(1,7)
    assert dp<=F(1,7)
    if l==172:
        assert dp==dz==0 and dq==F(12,d) and dt==a/d and du==db==F(12,d)
    else:
        assert dp+dz<=F(1,7)
        assert dp+dq+dt+du+2*dz+2*db<a/d
 print('PASS slopes',n,flush=True)
print('CPU',time.process_time())
