"""Interval bounds for the degree-two construction at the exact 189 optimum.
The core of the two-ray argument (equalities) is analytic. This script
proves strict bounds on nontight coordinates and all off-event transfers.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('closer2.py'))).items()if not k.startswith('__')})
mod=runpy.run_path(str(Path(__file__).with_name('exactroot.py')))
Iv=mod['interval']
def runbox():
    config(189)
    W,val=mod['root']()
    B,x,y,eta,t,ux,uy,vx,vy,K=W
    h=(276-B)/4
    M=B-134
    D=Q(120)
    a0=(72*y-720)/132
    b0=y-a0
    fx=134*(1+ux)
    fy=126+132*uy
    rx=134*vx
    ry=M*vy
    assert 4<h<5 and 124<M<125
    assert 0<x<134 and 10<y<120 and 0<a0<60 and 0<b0<60
    assert 0<fx and 60<fy and a0*M/y<60 and b0*M/y<72
    # Formula checks in the parameter box. The remaining tightly bounded
    # coordinates are handled using exact identities in DEGREE2.ru.md.
    assign0.__globals__.update(B=B,x=x,y=y,h=h,r=B-254,M=M,a0=a0,b0=b0,fx=fx,fy=fy,rx=rx,ry=ry)
    count=0
    for q in UV:
        for tau,a,b in product([Q(),Q(1)],[Q(),60+12*q[3]],[Q(),60+12*q[4]]):
            U,S0=assign0(q,B-254,0,a,b,tau)
            for i in [1,3]:assert 0<S0[i,4]<108
            count+=1
    print('strict S14 S34 corners',count)
    def sample(q):
        tau,a,b,H,G=modes0(q,K)
        f=residual2(q,H,G)
        U,S0=assign0(q,B-254,0,a,b,tau)
        results={}
        for i,j in permutations(letters,2):
            for o in (0,1):
                l=E[i]+o
                sign=1-2*o
                results[l,-1,S(i,j)]=sign*S0[i,j]
                results[l,-2,T(j)]=sign*U[i,j]
                results[l,0,T(j)]=12*(sign*f[i,j]+o*(1-q[j]))
                for c in letters:
                    z=0 if c==i else 1-q[j]-(c==j)*q[i]
                    results[l,c,T(j)]=12*(sign*z+o*(1-q[j]))
        for l,sign in [(172,1),(173,-1),(182,-1),(183,1)]:
            results[l,-2,'0013']=sign*26*tau
        return results
    grid={}
    for i,j in product(letters,repeat=2):
        grid[i,j]=sample({k:Q((i==k)+(j==k),2)for k in letters})
    hits=[]
    worst=Q()
    for z in letters:
        for i,j in combinations(letters,2):
            rows={l:Counter()for l in weights}
            for k,x0 in grid[z,i].items():
                a,c,y0=k
                rows[a][c,y0]=4*(x0-grid[z,j][k])-grid[i,i][k]+grid[j,j][k]
            for l,row in rows.items():
                m=B+24 if l==172 else weights[l]
                for c in A0:
                    signed=obs(row,c)
                    if (z,i,j,l,c)==(2,3,4,172,0):
                        event={'00003','00004','00013'}
                        for y0,x0 in signed.items():
                            assert x0>0 if y0 in event else x0<0
                        hits.append((z,i,j,l,c))
                    else:
                        upper=sum(abs(v0)for v0 in signed.values())/(Q(2)*Iv(m))+(Q(7,270)if l==168 else 0)
                        assert upper<val
                        worst=max(worst,upper.h)
    assert len(hits)==1
    print('all other directions',float(worst),'target',val)
    assert Q(254,266)*K<val and (266*K+56)/290<val
    assert (520+Q(736)+12*K)/290<val and 368**2>=2*266*254
    print('other classes strictly bounded')
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    runbox()
    print('PASS CPU seconds',time.process_time())
