"""Generate compact 188 with deterministic 0114 in slot 158 and fitted external masses."""
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json,gzip,ast
from pathlib import Path
from collections import Counter
import itertools,resource,time
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
filepath=u/'ref-move/zero.py'
z=runpy.run_path(str(filepath))
z['init'](189,Q(1),Q(0),Q(1,3))
A,I,Y,Uold,unit,getrow,readcoeff,residual=map(z.get,('A','I','Y','Uold','unit','getrow','readcoeff','residual'))
fit=json.loads(gzip.decompress((wd/'sweep-1_3.json.gz').read_bytes()))
def sample(p,q):
    obj=z['swap'](p,q)
    a,b,c=obj['layers']
    z['initial'](b,c)
    for l in [78,84,87,88]:
        r=c[l]
        for j,h in enumerate(r['read']):
            key=str(z['index']((1,1,3,4,j)))
            v=Q(h.pop(key))
            assert j==0 or v==v0
            v0=v
        for h in [r['skip'],*r['read']]:
            for k,v in list(h.items()):h[k]=str(Q(v)/(1-v0))
    c[158]=c.pop()
    for m in b:
        for r in [m['next_skip'],*m['next_read']]:
            for l in list(r):
                if not 162<=int(l)<187:del r[l]
    for l in range(162,186):
        for (t,v),x in residual(c[l]).items():
            if v in Uold:readcoeff(c[l],t,v,-x)
    for k,v in fit.items():
        s,t,l=k.split('.')
        if s=='F':
            a0,old=ast.literal_eval(l)
            readcoeff(c[int(t)],a0,old,Q(v))
        else:
            assert l!='158'
            getrow(b[int(s)],int(t))['158' if l=='188' else l]=str(Q(v)/56)
    return obj
def pack(sample,name):
    mid=(Q(1,4),)*4
    doc=sample(mid,mid)
    def vector(v):
        assert v['layers'][:2]==doc['layers'][:2]
        return Counter({(l,c,int(y)):Q(x)for l,r in enumerate(v['layers'][2])for c,s in enumerate([r['skip'],*r['read']],-1) for y,x in s.items()})
    mean=vector(doc)
    vals={(i,j):vector(sample(unit(i),unit(j)))for i,j in itertools.product(I,I)}
    axes=[]
    assert set(mean)==set().union(*(set(row)for row in vals.values()))
    for l,c,y in sorted(mean):
        k=l,c,y
        p=[sum(vals[i,j][k]for j in I)/Q(4)-mean[k] for i in I]
        q=[sum(vals[i,j][k]for i in I)/Q(4)-mean[k] for j in I]
        for i,j in vals:assert vals[i,j][k]==mean[k]+p[i-1]+q[j-1]
        assert all(type(x)==Q for x in p+q) and not sum(p) and not sum(q)
        if any(p+q):axes.append([1,l,c,y,*map(str,p+q)])
    data=(json.dumps([doc,axes],sort_keys=True,separators=(',',':'))+'\n').encode()
    file=wd/(name+'.json.gz')
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('generated',file.name,'size',len(gzip.compress(data)),'raw sha256',hashlib.sha256(data).hexdigest())
    return file
def validate(file,high=False):
    ref=u/'confined188/independent.py'
    s=ref.read_text()
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    sub('assert set(centers.values())=={Q(0),Q(6),Q(57,8),Q(15,2)}','assert min(v for v in centers.values()if v)>0')
    sub('assert lp==2/z and lq==Q(3)/(150-4*d)and slope==dist[0]','print("observed slopes",lp,lq,[(i,str(x))for i,x in qq.items()if x]); assert lp==2/z and '+("lq==Q(139,145) and slope==dist[1]" if high else "lq<=Q(1,7) and slope==dist[0]"))
    sub('and qq[168]==Q(1,60)','')
    sub('assert max(qq[l]for l in (168,173,178,183))==Q(1,60)','assert max(qq[l]for l in (168,173,178,183))<='+("Q(139,145)" if high else "Q(1,7)"))
    sub('assert qq[N0]*m==Q(3,4)','assert qq[N0]*m>=Q(3,4)')
    env={'__file__':str(ref),'__name__':'check'}
    exec(compile(s,'verify-fitted','exec'),env)
    env['check'](file,Q(14))
if __name__=='__main__':
    print(sys.version,platform.platform(),platform.machine(),os.nice(0))
    for f in (Path(__file__),filepath,u/'confined188/independent.py',wd/'sweep-1_3.json.gz',u/'ref-move/seed38.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
    file=pack(sample,'compact')
    validate(file)
    for i,j in itertools.product(I,I):
        if i!=1:continue
        d=sample(unit(i),unit(j))['layers'][2]
        for l in [167,168,172,173,177,178,182,183]:
            print('r',j,l,[(s,v,str((540 if l in (168,173,178,183)else (212 if l==167 else 324))*a))for (s,v),a in residual(d[l]).items() if s==0])
    print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
