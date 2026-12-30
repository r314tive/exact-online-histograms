"""Replacement residual for the e2 pivot, with free helper coordinate x=f32.
The original strong.py polytope and support test apply unchanged to S and P.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('strong.py'))).items()if not k.startswith('__')})
def newres(q,H,G,x):
    a,b,c,d=[q[i]for i in letters]
    return {(1,2):1-b-a/2, (1,3):1-c, (1,4):1-d-a/2,
            (2,1):1-H, (2,3):G, (2,4):H-G,
            (3,1):Q(1,2)+H-G+d-a/2-x, (3,2):x, (3,4):1-d-H+G+a/2,
            (4,1):Q(1,2)-3*a/2+G-d+x, (4,2):1-b+a/2-x, (4,3):1-c-G}
def pivotpoint(q0,r,t,a,b,H,G,x):
    changes.__globals__['residual']=lambda q,H,G:newres(q,H,G,x)
    return point(1,q0,r,0,a,b,t,H,G)
def pivotcolumns(r):
    rows=[pivotpoint(j,r,0,0,0,0,0,0)for j in letters]
    rows.extend(pivotpoint(1,r,*(Q(i==j)for j in range(6)))for i in range(6))
    return rows
def audit(r):
    h,v,C,L,M,T0=params(r,0)
    w=278+r
    P=pivotcolumns(r)
    lims=[]
    lo=0
    for l in weights:
        size=[Q()]*7
        maxlow=Q()
        m=w if l==172 else weights[l]
        for c in A0:
            rows=[obs(col[l],c)for col in P]
            dirs=[sub(row,rows[0]) for row in rows[4:]]
            V,MA,MB,MH,MG,MX=dirs
            mx=max(tv(sub(x,y))for x,y in combinations(rows[:4],2))
            size=[max(u,v0)for u,v0 in zip(size,[mx,*map(tv,dirs)],strict=True)]
            if l==172:
                assert not MX and mx<=12 and tv(V)<=T0 and max(tv(MA),tv(MB))<=1
                if c==0:
                    assert V==Counter({'00013':T0,'00001':h-60,'00034':M/2-108,'00014':M/2-108+3*h})
                    assert MA==Counter({'00003':1,'00034':Q(-1,2),'00014':Q(-1,2)})
                    assert MB==Counter({'00004':1,'00034':Q(-1,2),'00014':Q(-1,2)})
                    assert MH==Counter({'00004':12,'00001':-12})
                    assert MG==Counter({'00003':12,'00004':-12})
                    assert mx==0
                else:assert not MH and not MG
            def low(q):
                t=(1+q[3]-q[4])/2
                return t,C*t/2,L*t/2,t+q[1]/2,q[2]/2,(1-q[2]+q[1])/2
            for i,j in combinations(letters,2):
                vec=sub(rows[i-1],rows[j-1])
                for x,y,z in zip(low(UV[i-1]),low(UV[j-1]),dirs,strict=True):
                    vec.update({k:(x-y)*b for k,b in z.items()})
                if l==172 and c==0 and (i,j)==(3,4):
                    assert sum(vec[y]for y in ('00003','00004','00013'))==T0+(C+L)/2+12
                maxlow=max(maxlow,tv(vec))
        W,T1,ma,mb,HH,GG,XX=size
        pextra=Q(7,270)if l==168 else Q()
        if l!=172:
            bound=pextra+(5*W/24+T1+72*(ma+mb)+HH+GG+XX)/m
            lims.append(bound)
            assert bound<Q(17,20)
        assert maxlow+pextra*m<=T0+(C+L)/2+12 if l==172 else maxlow/m+pextra<Q(7,10)
        print(l,*show(size),'low',maxlow/m+pextra)
    print('r',r,'non-target max',max(lims),'low endpoint',(T0+(C+L)/2+12)/w)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    check()
    for q,H,G,x in product(UV,[Q(),Q(1)],[Q(),Q(1)],[Q(),Q(1)]):
        f=newres(q,H,G,x)
        assert [sum(f[i,j] for j in letters if i!=j)for i in letters]==[2,1,Q(3,2),Q(3,2)]
        assert all(sum(f[i,j] for i in letters if i!=j)==2*(1-q[j])for j in letters)
    for r in [Q(),Q(12)]:audit(r)
    print('PASS CPU seconds',time.process_time())
