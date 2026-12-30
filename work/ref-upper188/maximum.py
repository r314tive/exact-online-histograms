"""Sharp 188. Adapt E2 by swapping roles 1,3 only in row 2. All masses measured at 12x."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,resource,os,runpy,platform,itertools,time
from collections import Counter
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u0=wd.parent
B=runpy.run_path(str(wd/'kpack2.py'))
C=B['C'];fold=B['fold']
I,A,key,add,change,M,E,S,T,params=map(C.get,('I','A','key','add','change','M','E','S','T','params'))
unit=B['unit']
def assign(q):
    r=Q(12);t=(1+q[2]-q[1])/2;g=12*q[2]
    v,h,k,F,w=params(189,r)
    u={(2,3):k+(60-k)*t+g,(2,1):(34+v-h-4*k)*(1-t)+(h+k)*t,(2,4):h+(60-h)*t}
    s={(2,3):108+(3*h-108)*t,(2,1):108+(r-108)*t-g,(2,4):3*k+(108-3*k)*t}
    for i,b in ((1,-20),(3,0),(4,20)):
        u[i,2]=28+8*q[1]+b*t
        s[i,2]=108-s[2,i]
        for j in (1,3,4):
            if j!=i:u[i,j]=42+12*q[j-1]-u[2,j]/2
    s[1,3]=Q(4)
    s[1,4]=178-s[1,2]-sum(u[1,j]for j in I if j!=1)
    s[3,4]=292-s[3,2]-sum(u[3,j]for j in I if j!=3)-108
    for (i,j),val in tuple(s.items()):s.setdefault((j,i),108-val)
    for i,a in enumerate((182,250+v,288,288),1):
        vv=v*t if i==2 else v*(1-t) if i==4 else Q()
        assert sum(u[i,j]+s[i,j]for j in I if j!=i)+vv==a
        assert sum(u[j,i]for j in I if j!=i)==84+24*q[i-1]
        for j in I:
            if j!=i:
                assert 0<=u[i,j]<=60+12*q[j-1] and 0<=s[i,j]<=108,(q,i,j,u[i,j],s[i,j])
    return u,s,v*(1-t)
def corrections(q):
    z=Counter()
    for x,rows in [(q[1],{2:{1:6,3:-3,4:-3},3:{1:-3,4:3},4:{1:-3,3:3}}),
                   (q[2],{2:{1:-6,4:6},3:{1:3,2:3,4:-6},4:{1:3,2:-3}})]:
        for i,row in rows.items():
            for j,a in row.items():z[i,j]+=x*a
    assert all(not sum(z[i,j]for j in I)and not sum(z[j,i]for j in I)for i in I)
    return z
def sample(p,q):
    f0=B['sample'](p,q)
    _,rows,f=f0['layers']
    u,s,delta=assign(q);dz=corrections(q)
    v,h,k,F,w=params(189,Q(12))
    assert w==290 and w-12==278
    for i,j in itertools.permutations(I,2):
        l=E[i]
        ds=s[i,j]-M[i]*Q(f[l]['skip'].get(key(S(i,j)),0))
        du=u[i,j]-27-3*q[i-1]-9*q[j-1]
        for ll,factor in ((l,Q(1,M[i])),(l+1,Q(-1,540))):
            change(f[ll],S(i,j),ds*factor)
            change(f[ll],T(j),du*factor)
            add(f[ll]['read'][0],key(T(j),0),dz[i,j]*factor)
    for i,sign in ((2,-1),(4,1)):
        l=E[i]
        change(f[l],'0013',sign*delta/M[i])
        change(f[l+1],'0013',-sign*delta/540)
    tr=rows[33]['next_read'][0]
    assert Q(tr['172'])==Q(18,41)
    for l,a in ((172,w),(137,50-v),(8,5*h),(7,5*k)):
        assert l==172 or str(l)not in tr
        if a:tr[str(l)]=str(Q(a,738))
    law=f[172]
    for word,cnt in [('0134',50-v),('00014',3*h),('0001',h+k),('0004',h),('00013',3*k),('0003',k)]:
        change(law,word,-Q(cnt,324))
    for row in (law['skip'],*law['read']):
        for a,b in row.items():row[a]=str(Q(b)*324/w)
    return f0
if __name__=='__main__':
    print(sys.version,platform.platform(),platform.machine(),os.nice(0))
    for f in (Path(__file__),B['fitpath'],u0/'confined188/independent.py',wd/'fold.py',wd/'tri.py',wd/'kpack2.py',u0/'ref-move/zero.py',u0/'ref-move/construct.py',u0/'ref-move/seed38.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u0))
    for j in I:
        x=assign(unit(j))
        print('s',j,{k:str(a)for k,a in x[1].items()})
    file=fold['pack'](sample,'maximum')
    runpy.run_path(str(wd/'independent.py'))['check'](file,Q(14))
    print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
