"""Sharp q-affine example. All edit masses use the 12x convention of ref-move."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip,itertools
from pathlib import Path
from collections import Counter
import resource,time
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
fold=runpy.run_path(str(wd/'fold.py'))
C=runpy.run_path(str(u/'ref-move/construct.py'))
A,I,E,M,Y,S,T,add,key,change=map(C.get,('A','I','E','M','Y','S','T','add','key','change'))
unit=fold['unit']
def sample(p,q):
    obj=fold['sample'](p,q)
    a,b,c=obj['layers']
    for l,weight in [(166,-288),(169,540),(170,140)]:
        for v,x in [('0034',-16),('0024',8),('0023',8)]:
            add(c[l]['read'][0],key(v,0),p[0]*x/weight)
    return obj
def assign(q):
    t=(1+q[0]-q[2])/2
    u={(2,1):60*t+12*q[0],(2,4):60*t,(2,3):60*(1-t)+12*q[2]}
    s={(2,1):114-103*t-6*(q[0]+q[2]),(2,3):114-103*t-6*(q[0]+q[2]),(2,4):108*t}
    for i,B in ((1,-20),(3,0),(4,20)):
        u[i,2]=28+8*q[1]+B*t
        s[i,2]=108-s[2,i]
        for j in (1,3,4):
            if j!=i:u[i,j]=42+12*q[j-1]-u[2,j]/2
    s[1,3]=Q()
    s[1,4]=182-s[1,2]-sum(u[1,j]for j in I if j!=1)
    s[3,4]=288-s[3,2]-sum(u[3,j]for j in I if j!=3)-108
    for (i,j),v in tuple(s.items()):s.setdefault((j,i),108-v)
    for i,A0 in enumerate([182,288,288,288],1):
        vv=38*t if i==2 else 38*(1-t) if i==4 else Q()
        assert sum(u[i,j]+s[i,j]for j in I if j!=i)+vv==A0,(i,q,t,u,s)
        assert sum(u[j,i]for j in I if j!=i)==84+24*q[i-1]
        for j in I:
            if j!=i:
                assert 0<=s[i,j]<=108,('S',i,j,s[i,j],q,t)
                assert 0<=u[i,j]<=60+12*q[j-1],('T',i,j,u[i,j],q,t)
    return u,s,38*(1-t)
def linear(p,q):
    obj=sample(p,q)
    _,rows,f=obj['layers']
    u,s,delta=assign(q)
    for i,j in itertools.permutations(I,2):
        l=E[i]
        ds=s[i,j]-M[i]*Q(f[l]['skip'].get(key(S(i,j)),0))
        du=u[i,j]-27-3*q[i-1]-9*q[j-1]
        for ll,factor in ((l,Q(1,M[i])),(l+1,Q(-1,540))):
            change(f[ll],S(i,j),ds*factor)
            change(f[ll],T(j),du*factor)
    for i,sign in ((2,-1),(4,1)):
        l=E[i]
        change(f[l],'0013',sign*delta/M[i])
        change(f[l+1],'0013',-sign*delta/540)
    tr=rows[34]['next_read'][0]
    assert Q(tr['173'])==Q(15,23)
    for l,v in ((173,290),(127,38),(128,116),(131,96)):
        assert l==173 or str(l)not in tr
        tr[str(l)]=str(v/Q(828))
    for v,z in [('0013',38),('0014',116),('0034',96)]:
        change(f[173],v,-Q(z,540))
    for row in (f[173]['skip'],*f[173]['read']):
        for k,v in row.items():row[k]=str(Q(v)*540/290)
    return obj
if __name__=='__main__':
    print(sys.version,platform.platform(),platform.machine(),os.nice(0))
    for f in (Path(__file__),wd/'fold.py',u/'ref-move/zero.py',u/'confined188/independent.py',wd/'sweep-1_3.json.gz',u/'ref-move/seed38.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
    for hi,name,fn in [(False,'compactfix',sample),(True,'hit',linear)]:
        file=fold['pack'](fn,name)
        fold['validate'](file,hi)
    print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
