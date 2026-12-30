"""Price-21 family generator. No solver, only six rational anchor files and field.py.
--emit D uses D=2/Lp, --d d uses the rational q-cap parameter.
--emit join and --emit end output algebraic tables for sqrt(9105) and sqrt(22).
The JSON in stdout is [doc,axes]. A number a~b means a + b sqrt(M).
"""
import os,sys,runpy,json,gzip,argparse,platform
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from hashlib import sha256
from math import isqrt
assert __debug__
wd=Path(__file__).resolve().parent
extension=runpy.run_path(str(wd/'field.py'))['extension']
def encode(table):return (json.dumps(table,sort_keys=True,separators=(',',':'))+'\n').encode()
def distinct(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
def load(tag):
    raw=gzip.decompress((wd/(tag+'.json.gz')).read_bytes())
    doc,axes=json.loads(raw,object_pairs_hook=distinct)
    assert encode([doc,axes])==raw
    return doc,axes
def Dc():return extension(9105)(105,1)/20
def De():return extension(22)(3,F(3,2))
def from_cap(d):
    assert isinstance(d,F) and d>=F(25,3)
    assert 97-2*d>0 and (97-2*d)**2>=4950,'requested d exceeds the last cap of this branch'
    if d<=12:return 4*d/5,None
    if 4*d*d-9*d-564<=0:return 2*(d+12)/5,None
    x=2265+60*d
    m=x.numerator*x.denominator
    if isqrt(m)**2==m:return (45+F(isqrt(m),x.denominator))/10,None
    return extension(m)(45,F(1,x.denominator))/10,m
def params(D):
    if type(D)is int:D=F(D)
    assert D>=F(20,3) and 2*D*D-12*D-81<=0
    L=2/D
    if D<=F(48,5):
        d=5*D/4
        return D,L,d,F(12),F(0),F(0),3*d/5,2*d/5
    a=5*D/2-12
    t=max(F(0),2*(a-13))
    z=F(5,2)-12*L
    n=(1+t/2)/L
    w=max(F(3,2)-t/2+z,F(3,2)+t/6+z/3)/L
    d=n+w
    assert d==max(a,F(5,3)*D*(D-9)-4)
    assert F(27,2)-t>=d and 0<=z<=F(1,8)and F(36,5)<=w<=F(33,4)
    return D,L,d,a,t,z,w,n
def grid(a,z):
    row=[('A',F(13)-a,F(12)),('B',a-12,F(13))]if a<=13 else [('B',131-10*a,F(13)),('C',10*a-130,F(131,10))]
    for tag,h,b in row:
        for i,k in enumerate([1-8*z,8*z]):
            if h*k:yield tag+'-'+str(i),b,h*k
def rows(row,prefix=''):
    yield -1,row[prefix+'skip']
    yield from enumerate(row[prefix+'read'])
def mass(a):
    return {170:F(12),167:F(51,2),175:F(33,4),172:F(97,4),186:F(5),
          180:a,185:a,177:F(75,2)-a,182:F(75,2)-a}
def blend(a,z):
    tr=Counter();law=Counter();total=F(0)
    for tag,b,q in grid(a,z):
        doc,ax=load(tag)
        m=mass(b)
        total+=q
        for s,row in enumerate(doc['layers'][1]):
            for c,edges in rows(row,'next_'):
                for l,v in edges.items():tr[s,c,int(l)]+=q*F(v)
        for l,row in enumerate(doc['layers'][2]):
            alpha=q*m.get(l,1)
            for c,values in rows(row):
                for y,v in values.items():law[l,c,int(y),0]+=alpha*F(v)
        for _,l,c,y,*vec in ax:
            alpha=q*m.get(l,1)
            for j,v in enumerate(vec,1):
                if v!='0':law[l,c,y,j]+=alpha*F(v)
    assert total==1
    return doc,tr,law
def build(D):
    D,L,d,a,t,z,w,n=params(D)
    doc,tr,law=blend(a,z)
    m=mass(a)
    def shift(l,E,u,k,cells,delta):
        if not delta:return
        m[l]+=delta
        m[E]-=delta
        tr[k,0,l]+=delta*F(2,123)
        tr[k,0,E]-=delta*F(2,123)
        for c in cells:
            tr[k+1,c,l]+=delta/69
            tr[k+1,c,u]-=delta/69
        for c,row in rows(doc['layers'][2][u]):
            for y,v in row.items():
                assert v=='1'
                law[l,c,int(y),0]+=delta
                law[E,c,int(y),0]-=delta
    shift(175,172,137,33,(1,3,4),w-F(33,4))
    shift(186,172,137,33,(-1,),n-5)
    if d<12:
        shift(170,167,29,44,(2,3,4),d-12)
        shift(180,177,135,26,(1,2,4),d-12)
        shift(185,182,134,20,(1,2,3),d-12)
    assert min(m.values())>0 and min(tr.values())>=0
    assert m[172]==F(75,2)-d==min(m[i]for i in [167,172,177,182])
    for row in doc['layers'][1]:
        for c,edges in rows(row,'next_'):edges.clear()
    for (s,c,l),v in tr.items():
        row=doc['layers'][1][s]
        if v:(row['next_skip']if c<0 else row['next_read'][c])[str(l)]=str(v)
    for row in doc['layers'][2]:
        for c,values in rows(row):values.clear()
    axes=[]
    for l,c,y in sorted({(l,c,y)for l,c,y,_ in law}):
        f=m.get(l,1)
        vec=[law[l,c,y,j]/f if law[l,c,y,j] else F(0) for j in range(9)]
        assert vec[0]+min(vec[1:5])+min(vec[5:9])>=0
        row=doc['layers'][2][l]
        if vec[0]:(row['skip']if c<0 else row['read'][c])[str(y)]=str(vec[0])
        if any(vec[1:]):axes.append([1,l,c,y,*map(str,vec[1:])])
    return doc,axes
def save(D,name):
    D,L,d,a,t,z,w,n=params(D)
    raw=encode(build(D))
    path=wd/(name+'.json.gz')
    assert path.is_file()
    assert gzip.decompress(path.read_bytes())==raw
    print('PASS',name,'D',D,'d',d,'L',L,'Lq',3/(150-4*d),'a',a,'T',t,'delta',z,'w',w,'n',n,'raw bytes',len(raw),'SHA256',sha256(raw).hexdigest())
if __name__=='__main__':
    args=argparse.ArgumentParser()
    g=args.add_mutually_exclusive_group()
    g.add_argument('--emit')
    g.add_argument('--d',type=F)
    opt=args.parse_args()
    if opt.emit or opt.d is not None:
        if opt.emit:
            D,m=(Dc(),9105) if opt.emit=='join'else(De(),22)if opt.emit=='end'else(F(opt.emit),None)
        else:
            D,m=from_cap(opt.d)
            assert params(D)[2]==opt.d
        if m is not None:print('radicand',m,file=sys.stderr)
        sys.stdout.buffer.write(encode(build(D)))
    else:
        print(platform.platform(), platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
        for D,name in [(F(20,3),'low'),(F(48,5),'twelve'),(F(10),'thirteen'),(Dc(),'join'),(De(),'end')]:
            save(D,name)
