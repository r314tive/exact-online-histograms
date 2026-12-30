"""Rebuild both modified tables from the report and compare raw answers and actual
preparations at all histories against cap. Independent of lower.py and project code.
Run from unrestricted with python3 -IBS ref-upper-degree/replay.py."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations_with_replacement,combinations,product
from pathlib import Path
import gzip,json,hashlib,time,sys,os,platform
assert __debug__
path=Path(__file__).resolve()
print(sys.version,platform.platform(),platform.machine(),(os.nice(0) if hasattr(os,'nice') else 'n/a'),'sha256',hashlib.sha256(path.read_bytes()).hexdigest())
start=time.process_time()
src=(path.parents[1]/'confined188/cap.json.gz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702'
b,co=json.loads(gzip.decompress(src))
A=range(5)
I=range(1,5)
cells=[''.join(t)for t in combinations_with_replacement('01234',5)]
first,sec,last=b['layers']
def add(x,i):return ''.join(sorted(x+str(i)))
def step(mu,L,x):
 z=Counter()
 for i,v in mu.items():
    for g in [L[i]['next_skip'],L[i]['next_read'][x]]:
        for j,t in g.items():z[int(j)]+=v*F(t)
 assert sum(z.values())==1
 return +z
orig=[{(c,cells[int(y)]):F(v)for c,g in enumerate([t['skip'],*t['read']],-1)for y,v in g.items()}for t in last]
def base(p,q):
 out=[Counter(t)for t in orig]
 for layer,i,c,k,*z in co:
    assert layer==1
    out[i][c,cells[k]]+=F(z[p-1])+F(z[q+3])
 return out
def atom(i,j):return '000'+''.join(str(t)for t in I if t not in(i,j))
def T(j):return '000'+str(j)
def fill(h,q,t):
 x={i:Counter()for i in I}
 for k,l,r in zip([T(1),T(3),T(4),atom(2,1),atom(2,3),atom(2,4),'0013'],
             [0,54-h,h,108,108,0,0],[60,h,60,3*h,29-4*h,108,13],strict=True):
    x[2][k]=r if t else l
 x[4]['0013']=13*(1-t)
 for i,b0 in zip([1,3,4],[-20,10,10],strict=True):
    for j in I:
        if j==i:continue
        x[i][T(j)]=28+8*(q==2)+b0*(1-4*h/29)*t if j==2 else 42+12*(q==j)-F(x[2][T(j)],2)
    x[i][atom(i,2)]=108-x[2][atom(i,2)]
 x[1][atom(1,3)]=0
 x[1][atom(1,4)]=182-sum(x[1].values())
 x[3][atom(3,1)]=108
 x[3][atom(3,4)]=288-sum(x[3].values())
 for i in [1,3]:x[4][atom(i,4)]=108-x[i][atom(i,4)]
 assert [sum(x[i].values())for i in I]==[182,270,288,281]
 return x
def update(v,w,delta):
 if len(w)==4:
    for c in A:v[c,add(w,c)]+=delta
 else:v[-1,w]+=delta
def prep(v):
 old={y.replace(str(c),'',1) for c,y in v if c>=0}
 return Counter({w:min(v[c,add(w,c)]for c in A) for w in old})
def lift(v):
 b=v.copy()
 b.update({(-2,w):f for w,f in prep(v).items()if f})
 return b
def check(v):
 assert all(type(a) in (int,F) for a in v.values()) and min(v.values())>=0
 assert all(str(c)in y for c,y in v if c>=0)
 assert all(sum(z for (d,y),z in v.items() if d in (-1,c))==1 for c in A)
 assert all(min(v[c,y]for c in A)==0 for d,y in v if d==-1)
def observe(v,c):
 return Counter({y:v[c,y]+v[-1,y]for d,y in v if d in(-1,c)})
def diff(v,w):
 d=v.copy();d.subtract(w)
 return Counter({k:t for k,t in d.items()if t})
def tv(v,w):return sum(abs(x)for x in diff(v,w).values())*F(1,2)
def machine(p,q,t,f,h):
 v=base(p,q)
 m=265-h
 x=fill(h,q,t)
 for i,l,scale in [(1,167,212),(2,172,324),(3,177,324),(4,182,324)]:
    pr=prep(v[l])
    for key,target in x[i].items():
        old=pr[key] if len(key)==4 else v[l][-1,key]
        delta=F(target)-scale*old
        if i in (3,4) and key in ('0001','0002'):
            delta+=F(324,1000)*(1 if (i==3)==(key=='0001')else -1)*(p==2)*f
        update(v[l],key,delta/scale)
        update(v[l+1],key,-delta/540)
 for k,a in [('0134',30),('00034',3*h),('0003',h),('0004',h),('00014',29-4*h)]:
    update(v[172],k,-F(a,324))
 v[172]=Counter({k:z*324/m for k,z in v[172].items()})
 if not h:v.append(Counter({(-1,'00014'):F(1)}))
 return v
def transitions(h):
 L=[dict(g)for g in sec]
 L[33]=dict(sec[33])
 L[33]['next_read']=list(sec[33]['next_read'])
 row=L[33]['next_read'][0]=dict(sec[33]['next_read'][0])
 assert F(row.pop('172'))==F(18,41)
 for i,w in ([(172,F(1031,2952)),(137,F(5,123)),(13,F(145,2952))] if h else
             [(172,F(265,738)),(137,F(5,123)),(188,F(29,738))]):
    row[str(i)]=w+F(row.get(str(i),0))
 return L
for h in (F(29,4),F(0)):
 L=transitions(h)
 size=188+(h==0)
 hist=Counter()
 seen=set()
 for j,c,d in product(range(126),A,A):
    mu=step({j:F(1)},first,c)
    p0=step(mu,sec,d);p1=step(mu,L,d)
    seen.update(p1)
    if set(p0)&{167,168,172,173,177,178,182,183} or p1!=p0:
        hist[tuple(sorted(p0.items())),tuple(sorted(p1.items()))]+=1
 assert seen==set(range(size))
 print(size,'3150 histories, affected',sum(hist.values()),'unique pairs',len(hist))
 archive={}
 for p,q in product(I,I):
    old=base(p,q)
    for t,f in product((0,1),(-1,0,1)):
        new=machine(p,q,t,f,h)
        changed={i for i in range(size) if i>=188 or old[i]!=new[i]}
        for i in changed:check(new[i])
        vals={i:lift(new[i])for i in changed|{13,137}}
        before={i:lift(old[i])for i in vals if i<188}
        for pair in hist:
            a,d=map(dict,pair)
            acc=Counter()
            for l in vals:
                for k,r in vals[l].items():acc[k]+=d.get(l,0)*r
                for k,r in before.get(l,{}).items():acc[k]-=a.get(l,0)*r
            assert not any(acc.values()),(size,p,q,t,f,acc)
        if f==0:archive[p,q,t]=new
 for p,q,t in archive:
    for l in [167,168,172,173,177,178,182,183]:
        v=archive[p,q,t][l]
        for c in A:
            actual=observe(v,c)
            dp=max(tv(actual,observe(archive[j,q,t][l],c))for j in I)
            dq=max(tv(actual,observe(archive[p,j,t][l],c))for j in I)
            dt=tv(actual,observe(archive[p,q,1-t][l],c))
            assert dp<=F(1,7)
            if l==172:assert dp==0 and dq<=12/(265-h) and dt<=(241-h)/(265-h)
            else:
                assert dp+dq+dt*(F(265-h,3)-12)/(241-h)+F(1,500)<F(1,3)
                assert dt*(265-h)<(241-h)
 v0,v1=[observe(archive[1,q,t][172],0)for q,t in [(4,0),(3,1)]]
 assert tv(v0,v1)==(253-h)/(265-h)
 print('PASS width',size,'raw and prepared masses at all histories, 4x4 vertices, two t, three hidden signs, slopes and B(1)',tv(v0,v1))
print('CPU seconds',round(time.process_time()-start,3))
