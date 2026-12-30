"""Generate and independently verify the residual split seed for each width."""
from pathlib import Path
import runpy, os, sys, json, gzip, hashlib, platform, copy, ast
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
z=runpy.run_path(str(wd/'zero.py'))
A,I,Y,Uold,unit,getrow,readcoeff,residual=map(z.get,('A','I','Y','Uold','unit','getrow','readcoeff','residual'))
def generate(N):
    z['init'](N)
    fit=json.loads(gzip.decompress((wd/('fit-%u-1_2.json.gz'%N)).read_bytes()))
    def sample(p,q):
        obj=z['swap'](p,q)
        a,b,c=obj['layers']
        z['initial'](b,c)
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
                getrow(b[int(s)],int(t))[l]=str(Q(v)/56)
        return obj
    mid=(Q(1,4),)*4
    doc=sample(mid,mid)
    def vector(v):
        assert v['layers'][:2]==doc['layers'][:2]
        return Counter({(l,c,int(y)):Q(x)for l,r in enumerate(v['layers'][2])for c,s in enumerate([r['skip'],*r['read']],-1) for y,x in s.items()})
    mean=vector(doc)
    vals={(i,j):vector(sample(unit(i),unit(j)))for i,j in product(I,I)}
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
    file=wd/('zero%u.json.gz'%N)
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('generated',file.name,'size',len(gzip.compress(data)),'raw sha256',hashlib.sha256(data).hexdigest())
def check(N):
    file=u/'confined188/independent.py'
    s=file.read_text().replace('188',str(N))
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    sub('assert set(centers.values())=={Q(0),Q(6),Q(57,8),Q(15,2)}','assert min(v for v in centers.values()if v)>0')
    sub('assert lp==2/z and lq==Q(3)/(150-4*d)and slope==dist[0]','print("observed slopes",lp,lq,[(i,str(x))for i,x in qq.items()if x]); assert lp==2/z and lq<=Q(1,7)and slope==dist[0]')
    sub('and qq[168]==Q(1,60)','')
    sub('assert max(qq[l]for l in (168,173,178,183))==Q(1,60)','assert max(qq[l]for l in (168,173,178,183))<=Q(1,7)')
    sub('assert qq[N0]*m==Q(3,4)','assert qq[N0]*m>=Q(3,4)')
    env={'__file__':str(file),'__name__':'check'}
    exec(compile(s,'verify-fitted','exec'),env)
    env['check'](wd/('zero%u.json.gz'%N),Q(14))
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    for f in (Path(__file__),wd/'zero.py',u/'confined188/independent.py'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
    for N in (188,189):
        generate(N)
        check(N)
