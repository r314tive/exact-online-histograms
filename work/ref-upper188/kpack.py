"""Generate and validate 188 via varying seventh skips in the pivot triples."""
from fractions import Fraction as Q
import runpy,gzip,json,os,sys,ast,time,platform,hashlib,itertools,resource
from pathlib import Path
from collections import Counter
wd=Path(__file__).resolve().parent
u=wd.parent
b=runpy.run_path(str(wd/'tri.py'))
env=b['env'];z=b['z'];g=b['initial'].__globals__
b['configure'](Q(1,2));b['choose'](Q(2,11),Q(2,11))
A,I,Y,Uold,unit,getrow,readcoeff,residual=map(z.get,('A','I','Y','Uold','unit','getrow','readcoeff','residual'))
fold=runpy.run_path(str(wd/'fold.py'))
C=runpy.run_path(str(u/'ref-move/construct.py'))
add=C['add']
fitpath=wd/'kfit2-1_2-2_11-2_11.json.gz'
fit=json.loads(gzip.decompress(fitpath.read_bytes()))
def sample(p,q):
    obj=b['swap'](p,q)
    a,mid,c=obj['layers']
    b['initial'](mid,c)
    c[158]=c.pop()
    for i,v in enumerate([170,174,176,177],1):
        j=131+2*i
        row=mid[j]
        sk=next(iter(row['skip']))
        d=Q(fit[f'K.{j}.0'])-56*Q(row['skip'][sk])
        words=[next(k for k,x in h.items()if Q(x)*56>=d)for h in row['read']]
        for s,f in [(j,1),(j+1,-Q(1,3)),(v,-Q(56,41))]:
            r=mid[s]
            add(r['skip'],sk,d*f/56)
            for x,h in enumerate(r['read']):add(h,words[x],-d*f/56)
            assert sum(map(Q,r['skip'].values()))*56==Q(fit[f'K.{s}.0'])
    for m in mid:
        for r in [m['next_skip'],*m['next_read']]:
            for l in list(r):
                if not 162<=int(l)<187:del r[l]
    for l in range(162,186):
        for (t,v),x in residual(c[l]).items():
            if v in Uold:readcoeff(c[l],t,v,-x)
    for k,v in fit.items():
        s,t,l=k.split('.')
        if s in ('K','C'):continue
        if s=='F':
            a0,old=ast.literal_eval(l)
            readcoeff(c[int(t)],a0,old,Q(v))
        else:
            assert l!='158'
            getrow(mid[int(s)],int(t))['158' if l=='188' else l]=str(Q(v)/56)
    return obj
if __name__=='__main__':
    print(sys.version,platform.platform(),platform.machine(),os.nice(0))
    for f in (Path(__file__),fitpath,u/'confined188/independent.py',wd/'fold.py',wd/'tri.py',u/'ref-move/zero.py',u/'ref-move/seed38.json.gz'):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.relative_to(u))
    file=fold['pack'](sample,'kbase')
    for j in I:
        d=sample(unit(1),unit(j))['layers'][2]
        for l in [167,168,172,173,177,178,182,183]:
            print('r',j,l,' '.join(''.join(map(str,v))+'='+str(x*z['mass'](l)*12)for (t,v),x in residual(d[l]).items() if t==0))
    fold['validate'](file)
    print('spent',time.process_time(),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
