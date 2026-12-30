"""Reconstruct the actual transition and decoder for 2<=D<=27.
Use build(n,q,blend) for a p-affine table, or machine(n,p,q,blend)
for a JSON-compatible document at one specified product point.
All p, q are lists/tuples in the natural order 1,2,3,4.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('pivotbasis.py'))).items()if not k.startswith('__')})
sharp=runpy.run_path(str(d/'sharp2.py'))
raw=gzip.decompress((d/'pivot-series.json.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='37c33708e1de30e01e68e97456a969e880f5c506e1933d6ce2df3b8c22949c9b'
cert=json.loads(raw)
def probs(data):
    q=dict(zip(letters,map(Q,data),strict=True))
    assert min(q.values())>=0 and sum(q.values())==1
    return q
def parameters(n,q,blend):
    assert isinstance(n,int) and 2<=n<=27 and 0<=blend<=1
    s=1-q[2]
    if n==2:
        r=sharp['r']
        high=(*sharp['modes'](q,sharp['K']),(s+q[1])/2)
    else:
        ex=cert[str(n)]['table']
        r,u=Q(ex['r']),Q(ex['u'])
        h,v,C,L,M,T0=params(r,0)
        t,a,B,g=[sum(Q(y,10**21)*s**j for j,y in enumerate(row))for row in ex['curves']]
        x=(u*s+(1-u)*s*s)/2
        G=(1-s)*g
        H=B+G
        g0=Q(ex['curves'][3][0],10**21)
        ray1=(Q(1,2),C/2,(L+r)/2,(1+s)/2,(1-s)*g0,s)
        ray3=(t,a,M*t-a,H,G,x)
        ray4=(1-t,C*(1-t),(L+r)*(1-t),1-H,Q(1,2)+x-B,s-x)
        high=tuple((q[1]*u1+q[3]*u3+q[4]*u4)/s for u1,u3,u4 in zip(ray1,ray3,ray4,strict=True)) if s else ray1
    h,v,C,L,M,T0=params(r,0)
    t0=(1+q[3]-q[4])/2
    low=(t0,C*t0/2,L*t0/2,t0+q[1]/2,q[2]/2,(s+q[1])/2)
    return r,tuple(x+blend*(y-x)for x,y in zip(low,high,strict=True))
def fixedq(v,q):
    return (sum(q[i]*dot(v,4,i)for i in letters),*v[1:4],0,0,0)
def build(n,data,blend=Q(1)):
    q=probs(data)
    r,(t,a,b,H,G,x)=parameters(n,q,Q(blend))
    h,v,C,L,M,T0=params(r,0)
    w=278+r
    u,s=assign(q,r,Q(),a,b,t)
    f=newres(q,H,G,x)
    assert 0<=t<=1 and 0<=a<=C+12*q[3] and 0<=b<=L+12*q[4] and a+b<=M
    extra={137:Q(12),127:38-v,8:5*h}
    assert w+sum(extra.values())==324
    middle=list(layers[1])
    out,dest=middle[33]
    route=dest[1].copy()
    assert route[172]==Q(324,738)
    route[172]=w/738
    for l,z in extra.items():route[l]=route.get(l,Q())+z/738
    assert min(route.values())>=0 and sum(route.values())==sum(dest[1].values())
    middle[33]=(out,[dest[0],route,*dest[2:]])
    rows={}
    for l in weights:
        rows[l]=Counter({k:fixedq(z,q)[0]for k,z in comp[l].items()})
    for i,j in permutations(letters,2):
        l=E[i]
        for key,z in [((-2,T(j)),u[i,j]),((-1,S(i,j)),s[i,j]),((0,T(j)),12*f[i,j])]:
            rows[l+1][key]+=rows[l][key]-z
            rows[l][key]=z
    amt=v*(1-t)
    for l,sign in [(172,-1),(173,1),(182,1),(183,-1)]:
        rows[l][-2,'0013']+=sign*amt
    for l,z in extra.items():
        for key,coeff in extras[l].items():
            assert not any(coeff[1:])
            rows[172][key]-=z*coeff[0]
    final=[]
    for l,(out,_) in enumerate(layers[2]):
        target=[{y:fixedq(z,q)for y,z in v0.items()}for v0 in out]
        if l in weights:
            m=w if l==172 else weights[l]
            row=rows[l]
            assert min(row.values())>=0
            rebuilt=[{y:z/m for (k,y),z in row.items()if k==-1}]
            for j in A0:
                vals=Counter()
                for (u,y),z in row.items():
                    if u in (-2,j):vals[old(y,j)]+=z/m
                rebuilt.append(vals)
            for dst,base in zip(target,rebuilt,strict=True):
                for y in set(dst)|set(base):
                    dst[y]=(base.get(y,Q()),*dst.get(y,Z)[1:])
                    if dst[y]==Z:del dst[y]
        for row in target:assert all(bary(z)>=0 for z in row.values())
        for row in target[1:]:assert add(total(row),total(target[0]))==(1,0,0,0,0,0,0)
        final.append((target,None))
    return [layers[0],middle,final],w
def machine(n,p,q,blend=Q(1)):
    p0=probs(p)
    raw,w=build(n,q,blend)
    def row(r):
        vals={str(Y.index(y)):sum(p0[i]*dot(z,i,4)for i in letters)for y,z in r.items()}
        return {k:str(t)for k,t in vals.items()if t}
    def route(r):return {str(l):str(u)for l,u in r.items()if u}
    def label(r,t):
        out={'skip':row(r[0]),'read':[row(v)for v in r[1:]]}
        if t is not None:out.update(next_skip=route(t[0]),next_read=[route(v)for v in t[1:]])
        return out
    return {'k':5,'layers':[[label(*pair)for pair in layer]for layer in raw]}
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for n,q,blend in [(2,[Q(1,10),Q(2,10),Q(3,10),Q(4,10)],Q(1)),(3,[0,1,0,0],Q(1)),(27,[Q(1,7),Q(2,7),Q(4,7),0],Q(5,7))]:
        print('D',n,'q',*map(str,q),'blend',blend,flush=True)
        tables,w=build(n,q,blend)
        replay.__globals__['deficit']=lambda w,b:fixedq(deficit(w,b),probs(q))
        replay(tables,mass=w)
        print('machine serialized size',len(json.dumps(machine(n,[1,0,0,0],q,blend))),flush=True)
    print('PASS CPU seconds',time.process_time())
