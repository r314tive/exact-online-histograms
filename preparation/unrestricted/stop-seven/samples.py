"""Black-box CLI replay. Decode the exact bytes emitted by each program."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,subprocess,json,runpy,re
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
raw=runpy.run_path(str(here.parent/'shorter-q/radical.py'))
early=runpy.run_path(str(here/'sentries.py'))['early']
P='1/2,1/6,1/9,2/9'
T='2/5,1/5,1/10,3/10'
v='1,0,0,0'
w='0,1,0,0'
def invoke(name,*parts):
    cmd=[sys.executable,'-IBS',str(here/(name+'.py')),*parts]
    out=subprocess.run(cmd,capture_output=True)
    assert out.returncode==0,(name,parts,out.stderr[-1100:])
    return out.stdout,out.stderr.decode('ascii')
def point(x):return tuple(map(Q,x.split(',')))
n=0
def emit(N,script,params,tail=(),field=None,price=None,q=T):
    global n
    doc,log=invoke(script,'--emit',*map(str,params),P,q,*tail)
    obj=json.loads(doc,object_pairs_hook=raw['strict'])
    assert [len(z)for z in obj['layers']]==[126,179,N]
    if field is None:field=0
    else:assert re.search(r'^radicand '+str(field)+r'$',log,re.M),(params,field,log[-1080:])
    if price is not None:assert re.search(r'(?:price|activations) '+str(price)+r' ',log),log[-900:]
    assert 'Lp Lq L 'in log
    assert (b'~'in doc)==bool(field)
    assert early(obj)
    assert raw['verify'](doc,point(P),point(q),N,field)
    n+=1
    print('PASS sample',n,script,*params,*tail,'query',q,'N',N,'field',field,'bytes',len(doc),hashlib.sha256(doc).hexdigest(),flush=True)
    return obj
def test():
    for N,b,limit,width,m in [
        (187,'3/130',False,187,0),(187,'3/122',True,187,0),
        (188,'1/44',False,188,0),(188,'Bstar',False,188,65521),
        (188,'Bt',False,188,916369),(188,'Bc',False,188,901),
        (188,'Bp',False,188,901),(188,'B5',False,188,901),(188,'B2',False,188,901),
        (188,'1/4',False,188,0),
        (188,'Ba',True,188,9105),(188,'Bm',True,188,22),(188,'Br',True,188,22),
        (188,'3/130',True,188,0),(189,'3/134',False,189,0),
        (189,'3/130',True,188,0),(189,'9/289',True,189,0),(189,'54/1663',True,188,0),
        (189,'9/212',True,188,0)]:
        emit(width,'products',(N,b),('--exact','--price21')if limit else ('--exact',),m)
    emit(189,'retain',('9/289',))
    for script,params,alt,b,high in [
        ('closed',('7/10',),('--point',v,'--power','3'),188,21),
        ('queries',(2,'1/3'),('--known',v,'--hidden'),188,17),
        ('blocks',(188,1,'983/1031'),('--known',v,'--hidden'),188,18),
        ('blocks',(189,2,'4'),('--known',v,'--four'),189,18)]:
        for t in (v,T):
            a=emit(b,script,params,price=14,q=t)
            x=emit(b,script,params,alt,price=14 if t==v else high,q=t)
            assert a['layers'][:2]==x['layers'][:2] and ((a==x)==(t==v))
    assert n==36
    for degree,extra,rank,m in [(1,(v,w),2,4),(2,(v,v),1,10),(3,(),0,20)]:
        txt,err=invoke('queries','--basis',str(degree),*(k for q in extra for k in ('--known',q)))
        lines=txt.decode().splitlines()
        assert not err and lines[0]==f'M {m} rank {rank} queries {m-rank}'
        assert len(set(lines))==len(lines)==1+m-rank
        print('PASS basis output',lines[0],hashlib.sha256(txt).hexdigest())
    txt,err=invoke('coins','--budget','9','5','3','3')
    assert not err and txt.splitlines()[0]==b'worst 3 worst expected 21/8'
    print('PASS CLI outputs',n,'decoded machines, 3 lists and a bit budget')
if __name__=='__main__':test()
