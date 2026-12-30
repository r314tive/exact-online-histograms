"""Small rational endpoints with the same transition table and maximizing event.
The affine constraints and these exact bounds allow interpolation below each endpoint.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('skew.py'))).items()if not k.startswith('__')})
quad=runpy.run_path(str(Path(__file__).with_name('quadratic.py')))
def check_low(mode,r,flip):
    k=Q()
    cols=columns.__globals__
    cols['flip']=flip
    h,v,C,L,M,T0=params(r,k)
    def parameters(q):
        if mode=='base':
            t=(1+q[2]-q[4])/2
            return t,Q(),Q(),q[1]+4*q[2]*q[3],q[2]*q[3]
        if mode=='reduced':
            return tuple(u+Q(7,5)*v for u,v in quad['modes'](q))
        t=(1+(1-2*flip)*(q[2]-q[4]))/2
        H=q[1]+(q[4] if flip else 2*q[2]*q[3])
        return t,C*t/2,L*t/2,H,q[2]/3
    if mode=='skew':
        cc=columns(r,k)
        target=(T0+(C+L)/2+(12 if flip else 24))/(278+r)
    else:
        cc=quad['columns'](r,k)
        if mode=='reduced':
            target=(T0*Q(24,5)+2*sum(quad[x] for x in ('A2','B2','A4','B4'))+48)/(278+r)
        else:target=(T0+48)/(278+r)
    def direction(z,i):
        u,v=UV[z-1],UV[i-1]
        m={k:(u[k]+v[k])/2 for k in letters}
        return tuple(4*b-3*a-c for a,b,c in zip(parameters(u),parameters(m),parameters(v),strict=True))
    slope={(z,i,j):tuple(a-b for a,b in zip(direction(z,i),direction(z,j),strict=True))for z in letters for i,j in combinations(letters,2)}
    hits=[]
    worst=Q()
    for l in weights:
        best=Q()
        scale0=(278+r if l==172 else weights[l])
        for c in A0:
            rows=[obs(col[l],c)for col in cc]
            changes=[sub(row,rows[0]) for row in rows[4:9]]
            for (z,i,j),values in slope.items():
                chord=sub(rows[i-1],rows[j-1])
                for row,x0 in zip(changes,values,strict=True):
                    chord.update({y:x0*a for y,a in row.items()})
                g=tv(chord)/scale0
                best=max(best,g)
                if (l,c,z,i,j)==(172,0,3,2,4):
                    desired=sum(chord[y]for y in ('00003','00004','00013'))/scale0*(1-2*flip)
                    assert desired==g==target,(desired,g,target)
        if l==168:best+=Q(7,270)
        assert best<=target,(mode,r,l,best,target)
        if l!=172:worst=max(worst,best)
    if mode!='reduced':assert target<Q(139,145)
    print(mode,'r',r,'flip',flip,'endpoint',target,'other labels at most',worst)
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for mode in ['base','reduced']:check_low(mode,quad['r'],False)
    for r in [Q(),Q(12)]:
        for flip in [False,True]:check_low('skew',r,flip)
    print('PASS CPU seconds',time.process_time())
