"""Generate rational candidates on rays from e2. All data verified in pivotcert.py."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('buildfinite.py'))).items()if not k.startswith('__')})
def roots(u):
    if u==1:return [-1],[]
    z=cm.sqrt(u*u-4*(1-u))
    return [(-u-z)/(2*(1-u)),(-u+z)/(2*(1-u))],[-1/(1-u)]
def objective(n,u):
    a,b=roots(u)
    return peak(lambda x:(weighted(n,a,x)+weighted(n-1,b,1-x))/2+u*(2*x-1))
def guess(n):
    best=max((v,u,x)for u in [j/10 for j in range(11)] for x,v in [objective(n,u)])
    return best
def candidate(n,u,xi,rt):
    r0,beta=rt
    v=cheby(n,rnd(cos(pi/(2*n))))
    G=add((Q(n,2),),*(mul(n-j,v[j])for j in range(1,n)))
    B=(Q(),*mul(beta,G))
    Z=fix(mul(-1,v[n]),Q())
    a,b=roots(u)
    h0=(1-xi)/2
    Pp=P(n,1,a,float(xi))
    Pm=P(n-1,1,b,float(1-xi))
    Wp=(1,rnd(u),1-rnd(u))
    Wm=(1,1-rnd(u))
    ap=fix(mul(Q(1,4),add(Wp,Pp)),xi/2)
    am=fix(mul(Q(1,4),add(Wm,Pm)),h0)
    ap=mix(ap,mul(xi/2,Wp))
    am=mix(am,mul(h0,Wm))
    C=Q(60);L=Q(109,2)+r0/4
    t=mul(Q(1,2),add((1,),Z))
    a3=add(mul(C,t),B)
    b3=add(mul(L+r0,t),mul(-1,B))
    shrink=Q(1,10**7)
    t=mix(t,(Q(1,2),))
    a3=mix(a3,(C/2,))
    b3=mix(b3,((L+r0)/2,))
    assert a3[0]==C/2 and b3[0]==(L+r0)/2
    return {'u':str(rnd(u)),'r':str(r0),'curves':[encode(x)for x in [t,a3,ap,am]]}
def oldnodes(n):
    h=angles(n)
    if n>=8:
        L=60-Q(28,15)
        h['W189']=nodes(n,[(60-38/15+12)/12])
        f=lambda y:6+float(L)*weighted(n,[-float(L)/12],y)/2+float(L)*A(n,1-y)
        z=peak(f)[0]
        h['Y189+']=nodes(n,[-float(L)/12],z)
        h['Y189-']=nodes(n,[],1-z)
    return h
def make():
    print(platform.platform(),sys.version,os.nice(0),sha256(Path(__file__).read_bytes()).hexdigest())
    results={}
    for n in range(3,28):
        s,u,x=guess(n)
        print(n,u,x,s/K(n),flush=True)
        cand=candidate(n,u,rnd(x),(Q(18,n*n),Q(50,n*n)))
        results[n]={'nodes':oldnodes(n),'table':cand}
    raw=json.dumps(results,separators=(',',':'),sort_keys=True).encode()
    file=d/'pivot-series.json.gz'
    if not file.exists():file.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(file.read_bytes())==raw
    print(file.name,len(raw),file.stat().st_size,sha256(raw).hexdigest(),'CPU seconds',time.process_time())
if __name__=='__main__':make()
