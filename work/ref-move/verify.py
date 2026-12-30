"""Exact checks for both high-B replacements. Check all changes per history
against the two independently replayed seeds. No solver imported.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,runpy,os,platform,time
from collections import Counter
from itertools import product, permutations, combinations
from functools import lru_cache
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
r=runpy.run_path(str(wd/'construct.py'))
A,I,Y,E,M,build,base,key,params=map(r.get,('A','I','Y','E','M','build','base','key','params'))
P=tuple(tuple(Q(i==j) for i in I) for j in I)
labs=tuple(l+j for l in E[1:]for j in (0,1))
def law(row):
    return Counter({(c,Y[int(y)]):Q(x)for c,rr in enumerate([row['skip'],*row['read']],-1)for y,x in rr.items()})
def obs(row,c):
    return Counter({s:row[-1,s]+row[c,s]for j,s in row if j in (-1,c)})
def diff(v,w):
    out=v.copy();out.subtract(w)
    return Counter({k:t for k,t in out.items()if t})
def tv(v,w):return sum(abs(x)for x in diff(v,w).values())*Q(1,2)
def lift(v):
    assert min(v.values())>=0
    assert all(c<0 or str(c)in s for c,s in v)
    assert all(sum(x for (b,s),x in v.items()if b in (-1,c))==1 for c in A)
    old={s.replace(str(c),'',1)for c,s in v if c>=0}
    out=v.copy()
    for x in old:
        z=min(v[c,''.join(sorted(x+str(c)))]for c in A)
        if z:out[-2,x]=z
    return out
def step(mu,L,x):
    z=Counter()
    for i,v in mu.items():
        for g in [L[i]['next_skip'],L[i]['next_read'][x]]:
            for j,t in g.items():z[int(j)]+=v*Q(t)
    assert sum(z.values())==1 and min(z.values())>0
    return z
def record(n,r0):
    v,h,k,F,w=params(n,r0)
    old=base(n,P[0],P[0])
    new=build(n,P[0],P[0],r0,0,0,0)
    first,sec=old['layers'][:2]
    first1,sec1=new['layers'][:2]
    assert first==first1
    for i in range(len(sec)):
        for t in sec[i]:
            if (i,t)!=(33,'next_read'):assert sec[i][t]==sec1[i][t]
            else:
                assert sec[i][t][1:]==sec1[i][t][1:]
                assert sum(map(Q,sec[i][t][0].values()))==sum(map(Q,sec1[i][t][0].values()))
    hist=Counter();seen=set()
    for j,c,d in product(range(126),A,A):
        mu=step({j:Q(1)},first,c)
        p0=step(mu,sec,d);p1=step(mu,sec1,d)
        seen.update(p1)
        if set(p0)&set(labs) or p1!=p0:
            hist[tuple(sorted(p0.items())),tuple(sorted(p1.items()))]+=1
    assert seen==set(range(n))
    print('N',n,'supplement',r0,'V,h,k,F,w',*params(n,r0),'3150 histories affected',sum(hist.values()),'unique pairs',len(hist))
    # Coefficient identity on the original seed. It applies without rescaling to any array.
    for a,d in hist:
        aa=Counter(dict(a))
        assert len({aa[E[i]]/M[i]-aa[E[i]+1]/540 for i in I})==1
    return new['layers'][:2],hist
@lru_cache(None)
def original(n,i,j):
    doc=base(n,P[i],P[j])
    return {l:law(doc['layers'][2][l])for l in (*labs,7,13,137)}
def check(n,r0):
    layers,hist=record(n,r0)
    v,h,k,F,w=params(n,r0)
    den={l:b for i,l in enumerate(E)if i for l,b in ((l,w if i==2 else M[i]),(l+1,Q(540)))}
    count=0;points={}
    for i,j in product(range(4),repeat=2):
        p,q=P[i],P[j]
        hx=original(n,i,j)
        old={l:lift(y)for l,y in hx.items()}
        for t,g,z in product((0,1),sorted({Q(),r0*q[0]}),sorted({Q(),6*(q[0]+q[1]),-6*(q[0]+q[1])})):
            for x,y in ((0,0),(1,1),(-1,1),(1,-1),(-1,-1)) if i==0 else ((0,0),):
                doc=build(n,p,q,r0,t,g,z,x,y)
                assert layers==doc['layers'][:2]
                f=doc['layers'][2]
                got={l:law(f[l])for l in hx}
                for l in (7,13,137):assert got[l]==hx[l]
                new={l:lift(y0)for l,y0 in got.items()}
                # Reconstruct the changed 172 law before extraction in its old scale.
                merged={l:val.copy()for l,val in new.items()}
                b=Counter()
                for l,m in ((172,w),(7,5*k),(13,5*h),(137,50-v)):
                    for key,x0 in new[l].items():b[key]+=x0*m/Q(324)
                merged[172]=b
                # Check that every new minimum on read parts is the actual one.
                assert lift(Counter({key:x0 for key,x0 in b.items() if key[0]!=-2}))==b
                costs={l:diff(merged[l],old[l])for l in labs}
                total=Counter()
                for a in I:
                    l=E[a]
                    for key in costs[l].keys()|costs[l+1].keys():
                        assert M[a]*costs[l][key]+540*costs[l+1][key]==0
                        total[key]+=M[a]*costs[l][key]
                assert not any(total.values())
                # Direct raw aggregate and preparation on each of the 17 reached weight pairs.
                if i==0 and not x and not y:
                    for ap,dp in hist:
                        a,d=map(dict,(ap,dp))
                        acc=Counter()
                        for l in old:
                            for key,x0 in old[l].items():acc[key]-=a.get(l,0)*x0
                            for key,x0 in new[l].items():acc[key]+=d.get(l,0)*x0
                        assert not any(acc.values()),(n,r0,i,j,t,g,z,acc)
                out={l:[obs(got[l],c)for c in A]for l in labs}
                if not x and not y:points[i,j,t,g,z]=out
                else:
                    ref=points[i,j,t,g,z]
                    rates={l:max(tv(out[l][c],ref[l][c])for c in A)for l in labs}
                    assert {l for l in rates if rates[l]}=={177,178,182,183}
                    assert max(rates.values())<=Q(1,3240)
                count+=1
    print('PASS angles, reflection, actual preparations, common T, hidden signs',count)
    sums=[]
    axes=[
        [((0,j,t,0,0),(0,i,t,0,0),1)for i,j in permutations(range(4),2)for t in range(2)],
        [((0,j,0,0,0),(0,j,1,0,0),1)for j in range(4)],
        [((0,0,0,0,0),(0,0,0,r0,0),r0 or 1)],
        [((0,0,0,0,0),(0,0,0,0,6),6)],
    ]
    for pairs in axes:
        arr={l:max(den[l]*tv(points[a][l][c],points[b][l][c])/scale for a,b,scale in pairs for c in A)for l in labs}
        assert all(arr[l]==arr[l+1]for l in E[1:])
        sums.append(arr)
    ds,dt,dg,dz=sums
    for name,row in zip(('q','t','g','z'),sums):
        print(name,*[str(row[l])for l in E[1:]])
    assert dt[172]==F and ds[172]==12 and dz[172]==1
    assert dg[172]==(1 if r0 else 0)
    assert max(ds.values())<=24 and max(dg.values())<=1 and max(dz.values())<=1
    for l in labs:
        if l==172:continue
        pl=Q(7,270)if l==168 else 0
        # At D=1, R=(wB-24)/F, B>=1/3. At D>=2 R>=0.8 K_D, L>=1. 
        if r0:
            assert dt[l]*w<F*den[l]
            assert pl+Q(1,500)+(ds[l]+dt[l]*(w/3-24)/F+12*dg[l]+12*dz[l])/den[l]<Q(1,3)
        # use constants 24 + 24 for each g,z and upper R,L<= K.
        assert pl+Q(1,500)+(ds[l]/Q(4)+dt[l]+15*dg[l]+Q(27,2)*dz[l])/den[l]<Q(4,5)*F/w,(l,n,r0)
    if r0:
        q1,q2=P[:2]
        law0=points[0,1,0,0,-6][172][0]
        law1=points[0,0,1,12,6][172][0]
        assert tv(law1,law0)==(F+24)/w
        print('D=1 input zero q2 -> q1',tv(law1,law0),[(a,str(v0*w))for a,v0 in sorted(diff(law1,law0).items())])
    vs=[
        ((0,2,0,0,0),(0,3,0,0,0)),
        ((0,2,1,0,0),(0,2,0,0,0)),
        ((0,0,0,r0,0),(0,0,0,0,0)),
        ((0,0,0,0,6),(0,0,0,0,-6)),
    ]
    vec=[diff(points[a][172][0],points[b][172][0])for a,b in vs]
    assert [w*sum(map(abs,x.values()))/2 for x in vec]==[6,F,r0,12]
    assert all(min(x[k0]for x in vec)>=0 or max(x[k0]for x in vec)<=0 for k0 in set().union(*vec))
    alt=diff(points[0,1,0,0,0][172][0],points[0,3,0,0,0][172][0])
    assert {word:val*w for word,val in alt.items()}=={'00001':-6,'00004':6}
    assert w*vec[1]['00001']==60-k and w*vec[1]['00004']==60-h
    assert {word:val*w for word,val in vec[3].items()}=={'00003':-12,'00004':12}
    if r0:
        assert {word:val*w for word,val in vec[2].items()}=={'00001':12,'00014':-12}
    print('PASS q2-q4 limiting vectors with (-6,0,+6) residual',F,r0,12)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    for f in (Path(__file__),wd/'construct.py',wd/'zero188.json.gz',wd/'zero189.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
    for n,r0 in product((189,188),(12,0)):check(n,r0)
