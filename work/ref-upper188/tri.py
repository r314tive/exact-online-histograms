"""Use an asymmetric three-way mixture of zero-input conventions with no local 158."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip,itertools
from pathlib import Path
from collections import Counter
import resource,time
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
filepath=u/'ref-move/zero.py'
z=runpy.run_path(str(filepath))
A,I,Y,Uold,unit,getrow,readcoeff,residual=map(z.get,('A','I','Y','Uold','unit','getrow','readcoeff','residual'))
z['init'](189,Q(1))
env=z['init'].__globals__
def configure(t):
    global rho
    rho=[Q(),Q(),t,(1-t)/2,(1-t)/2]
    assert 0<t<1
def swap(p,q):
    obj=z['zfix'](z['basic'](p,q))
    a,b,c=obj['layers']
    for l in range(162,186):
        for (k,v),x in residual(c[l]).items():readcoeff(c[l],k,v,-x)
    for i in [2,3,4]:
        pi=tuple(i if h==1 else 1 if h==i else h for h in A)
        env['pi']=pi
        old=z['zfix'](z['basic'](z['perm'](p),z['perm'](q)))['layers'][2]
        for l in range(162,186):
            w=z['fliplabel'](l)
            for (k,v),x in residual(old[w]).items():
                readcoeff(c[l],pi[k],z['flip'](v),x*rho[i]*Q(z['mass'](w),z['mass'](l)))
    return obj
def law(i):
    Z=Counter()
    for c in A:
        if c!=i:Z[c,Uold[i]]=Q(1)
        else:
            for j in I:
                if i!=j:Z[c,Uold[j]]=rho[j]/(1-rho[i])
    return +Z
def initial(b,c):
    for i in A:z['reset'](c[153+i],law(i))
    for i in [2,3,4]:
        t=theta[i]
        h=Counter({(k,Uold[j]):Q(1,3)for k in A for j in A if k!=j})
        h.subtract({k:x/3 for k,x in law(i).items()})
        for v in c[157+i]['skip']:c[157+i]['skip'][v]=str((1-t)/3)
        z['reset'](c[157+i],{k:x*t for k,x in (+h).items()})
    for l in (78,84,87,88):
        r=c[l]
        for j,h in enumerate(r['read']):
            key=str(z['index']((1,1,3,4,j)))
            v=Q(h.pop(key))
            assert j==0 or v==v0
            v0=v
        for h in [r['skip'],*r['read']]:
            for k,v in list(h.items()):h[k]=str(Q(v)/(1-v0))
def solve(face):
    spdir=u/'ref-displaced/spectrum'
    src=(spdir/'tflex.py').read_text()
    src=src[src.index("sp=face['sp']"):src.index('for i,r in enumerate(aff):')]
    src=src.replace('range(188)','range(189)').replace('if not 162<=l<187 and', 'if l!=158 and not 162<=l<187 and')
    s=(spdir/'flex.py').read_text()
    src+=s[s.index('def feasible('):s.index('    Path(__file__)')]
    current=dict(env,face=face,swap=swap,initial=initial)
    exec(compile(src,'tri-fit','exec'),current)
    if current.get('x'):return current['out']
def save(out,name):
    file=wd/(name+'.json.gz')
    data=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('saved',file.name,'size',file.stat().st_size,'raw sha256',hashlib.sha256(data).hexdigest())
def choose(x,y):
    global theta
    theta=(0,0,x,y,y)
def options():
    for x,y in [(Q(2,11),Q(1,10)),(Q(2,11),Q(2,11)),(Q(1,5),Q(1,9)),(Q(1,4),Q(1,7)),(Q(1,6),Q(1,11)),(Q(1,3),Q(1,3))]:yield x,y
if __name__=='__main__':
    print(sys.version,platform.platform(),platform.machine(),os.nice(0))
    for f in (Path(__file__),filepath,u/'ref-displaced/spectrum/tflex.py',u/'ref-displaced/spectrum/flex.py',u/'ref-move/seed38.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
    face=runpy.run_path(str(u/'common/rows.py'))
    for t0 in sys.argv[1:]:
        configure(Q(t0))
        env['swap']=swap
        z['test']()
        for x,y in options():
            print('TRY',t0,x,y,flush=True)
            choose(x,y)
            try:out=solve(face)
            except ValueError as ex:print('invalid',ex);continue
            if out:
                name=('tri-'+t0+'-'+str(x)+'-'+str(y)).replace('/','_')
                save(out,name)
                break
    print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
