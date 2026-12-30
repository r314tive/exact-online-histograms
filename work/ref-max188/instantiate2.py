"""Reconstruct rational degree-two tables in DEGREE2.ru.md.
Use machine(width,p,q,blend) for a JSON-compatible table at p,q.
Both vectors are in order 1,2,3,4. The mode width is 188 or 189.
"""
from pathlib import Path
import runpy
d=Path(__file__).resolve().parent
inst=runpy.run_path(str(d/'instantiate.py'))
globals().update({k:v for k,v in runpy.run_path(str(d/'closer2.py')).items()if not k.startswith('__')})
probs,fixedq=inst['probs'],inst['fixedq']
def build(width,data,blend=Q(1)):
    s=config.__globals__
    config(width)
    q=probs(data)
    blend=Q(blend)
    assert 0<=blend<=1
    r=s['r']
    w=s['w']
    cols=columns(r,Q())
    low=modes0(q,Q(1))
    high=modes0(q,K)
    args=tuple(a+blend*(b-a)for a,b in zip(low,high,strict=True))
    rows=evalrow(cols,q,args)
    middle=list(layers[1])
    out,dest=middle[33]
    route=dest[1].copy()
    assert route[172]==Q(324,738)
    route[172]=w/738
    for l,a in split0(r,Q()).items():
        if a:route[l]=route.get(l,Q())+a/738
    assert min(route.values())>=0 and sum(route.values())==sum(dest[1].values())
    middle[33]=(out,[dest[0],route,*dest[2:]])
    final=[]
    for l in range(width):
        if l==188:
            vec=[{'00014':c(Q(3,4))}]+[{old('0001',i):c(Q(1,4))}for i in A0]
        elif l in weights:
            m=w if l==172 else weights[l]
            vec=[]
            for j in [-1,*A0]:
                amounts=Counter()
                for (b,y),a in rows[l].items():
                    if b==j or j>=0 and b==-2:amounts[y if b==-1 else old(y,j)]+=a/m
                origin=layers[2][l][0][j+1]
                changed={}
                for y in set(amounts)|set(origin):
                    # cols uses p=e1. Restore the p-affine dependence
                    # from the affine original, subtracting its value at e1.
                    base=origin.get(y,Z)
                    f=(amounts.get(y,Q())-base[1],*base[1:4],0,0,0)
                    if f!=Z:changed[y]=f
                vec.append(changed)
        else:
            vec=[{y:fixedq(z,q)for y,z in v0.items()}for v0 in layers[2][l][0]]
        for row in vec:assert all(bary(z)>=0 for z in row.values())
        for row in vec[1:]:assert add(total(row),total(vec[0]))==(1,0,0,0,0,0,0)
        final.append((vec,None))
    return [layers[0],middle,final],w
def machine(width,p,q,blend=Q(1)):
    func=inst['machine']
    func.__globals__['build']=build
    return func(width,p,q,blend)
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for width,q,s in [(188,[Q(1,7),Q(1,7),Q(2,7),Q(3,7)],Q(1)),(189,[0,1,0,0],Q(1)),(189,[0,0,Q(2,5),Q(3,5)],Q(3,10))]:
        tables,w=build(width,q,s)
        replay.__globals__['deficit']=lambda w,b:fixedq(deficit(w,b),probs(q))
        replay(tables,mass=w)
        print('machine serialized size',len(json.dumps(machine(width,[1,0,0,0],q,s))),flush=True)
    print('PASS CPU seconds',time.process_time())
