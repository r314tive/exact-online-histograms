"""Rational verification for degrees 3 through 27 with the radial variable 1-q2."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('finite.py'))).items()if not k.startswith('__')})
def old_upper(n,h):
    def nodes(key,m=n):return rational_interpolation(h[key],m)
    K=sum(abs(c)for t,c in nodes('K'))
    def upper(L,x):return sum(max(0,c)-c*x for t,c in L)
    s1=nodes('S1');s2=nodes('S2',n-1)
    S=max(x+upper(s1,x)+upper(s2,1-x) for x in [Q(),Q(1,2)])
    comp={188:[],189:[]}
    if n<=16:
        r=Q(53,18) if n==3 else (Q(217,10*n*n)if n%2==0 else Q(28,n*n))
        for width,f in [(188,Q(485,2)+5*r/4),(189,254+r)]:
            comp[width].append((f*K+12*S)/(f+24))
    if n>=8:
        for width,key,C,L,T,w in [(188,'115',60,Q(115,2),128,Q(563,2)),(188,'117',60,Q(117,2),128,Q(565,2)),(189,'189',60-Q(38,15),60-Q(28,15),134+Q(66,15),290)]:
            W=sum((C+12-12*t)*abs(c)for t,c in nodes('W189'if width==189 else 'W'))
            plus=nodes('Y'+key+'+');minus=nodes('Y'+key+'-')
            def y(x):
                return sum((L+12*t)*max(0,c)-c*x for t,c in plus)+sum(L*max(0,-c)+c*x for t,c in minus)
            # Bound both the actual slopes and the printed objective including its extra term.
            Y=max(y(Q())+6,y(L/2),y(L))
            comp[width].append((T*K+W+Y+12*S)/w)
    return K,max(comp[188]),max(comp[189])
def direction2(fn,k,i,j):
    zero=fn[1][0]
    assert fn[3][0]==zero==fn[4][0]
    ui=fn[i][1:]if i!=2 else ()
    uj=fn[j][1:]if j!=2 else ()
    radial=tuple(t*v for t,v in enumerate(fn[k][1:]))
    return add(ui,mul(-1,uj),mul(int(i!=2)-int(j!=2),radial))
def check2(n,case,K):
    r,u=Q(case['r']),Q(case['u'])
    assert 0<=u<=1 and 0<=r<=12
    h=(22-r)/4
    C,L,T,w=Q(60),60-h,134+h,278+r
    M=C+L+r
    t3,a3,B3,v3=[tuple(Q(v,10**21)for v in z)for z in case['curves']]
    assert len(v3)<=n
    one=(Q(1),)
    t4=sub(one,t3)
    a4=mul(C,t4)
    b4=mul(L+r,t4)
    b3=sub(mul(M,t3),a3)
    assert a3[0]==a4[0]==C/2 and b3[0]==b4[0]==(L+r)/2 and b3[0]<L
    t={1:(Q(1,2),),3:t3,4:t4}
    a={1:(C/2,),3:a3,4:a4}
    b={1:((L+r)/2,),3:b3,4:b4}
    for j in [3,4]:
        for v in [t[j],sub(one,t[j]),a[j],b[j],sub((C,12*(j==3)),a[j]),sub((L,12*(j==4)),b[j])]:
            positive(v,n)
    # x3=(u*s+(1-u)*s^2)/2, x4=s-x3.
    x3=(0,u/2,(1-u)/2)
    x4=sub((0,1),x3)
    G3=sub(v3,(0,*v3))
    G4=sub(add((Q(1,2),),x3),B3)
    B4=sub(sub((Q(1,2),),x3),G3)
    H3=add(G3,B3);H4=add(G4,B4)
    G={1:(G3[0],-G3[0]),3:G3,4:G4}
    H={1:(H3[0],1-H3[0]),3:H3,4:H4}
    X={1:(0,1),3:x3,4:x4}
    assert H3[0]==Q(1,2)
    for j in (1,3,4):
        q={i:(int(i==2),int(i==j)-int(i==2))for i in [1,2,3,4]}
        p0,q0,r0,t0=[q[i]for i in (1,2,3,4)]
        xx,gg,hh=X[j],G[j],H[j]
        half=(Q(1,2),)
        f={(1,2):sub(sub(one,q0),mul(Q(1,2),p0)),(1,3):sub(one,r0),(1,4):sub(sub(one,t0),mul(Q(1,2),p0)),
           (2,1):sub(one,hh),(2,3):gg,(2,4):sub(hh,gg),
           (3,1):add(half,hh,t0,mul(-1,gg),mul(-1,xx),mul(-Q(1,2),p0)),(3,2):xx,(3,4):add(one,mul(-1,t0),mul(-1,hh),gg,mul(Q(1,2),p0)),
           (4,1):add(half,mul(-Q(3,2),p0),gg,mul(-1,t0),xx),(4,2):add(one,mul(-1,q0),mul(Q(1,2),p0),mul(-1,xx)),(4,3):sub(sub(one,r0),gg)}
        for (_,l),v in f.items():
            positive(v,n)
            positive(sub(sub(one,q[l]),v),n)
    target=T*(t3[1]-t4[1])+a3[1]-a4[1]+b3[1]-b4[1]+12*(H3[1]-H4[1])
    assert target>Q(17,20)*K*w
    for i,j in combinations(range(1,5),2):
        for k in (1,3,4):
            dt,da,db,dh,dg=[direction2(fn,k,i,j) for fn in (t,a,b,H,G)]
            rows=[(target,),mul(T,dt),da,db,mul(12,dh),mul(12,dg),mul(12,sub(dh,dg)),(12,)]
            rays_ok(rows,n-1,lambda lim,t0,a0,b0,h0,g0,hg0,f0:abs(t0)+abs(a0)+abs(b0)+max(abs(h0),abs(g0),abs(hg0),f0)<=lim)
    return target/w
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    raw=gzip.decompress(Path(__file__).with_name('pivot-series.json.gz').read_bytes())
    print('pivot-series.json.gz raw sha',sha256(raw).hexdigest())
    cert=json.loads(raw)
    rays_ok.__globals__.update(count=0,deep=0)
    print('n previous-188-upper previous-189-upper exact new new/K-lower exceeds-189')
    for n in range(3,28):
        record=cert[str(n)]
        K,old,old189=old_upper(n,record['nodes'])
        best=check2(n,record['table'],K)
        print(n,'%.9f'%float(old),'%.9f'%float(old189),best,'%.9f'%float(best),'%.9f'%float(best/K),int(best>old189),flush=True)
        assert best>old
    print('PASS 3-27. Bernstein cells',rays_ok.__globals__['count'],'max depth',rays_ok.__globals__['deep'],'CPU seconds',time.process_time())
