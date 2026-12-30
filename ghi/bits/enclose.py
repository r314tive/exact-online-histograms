"""Independent, directed integer bounds for the J9 conditional size.

Read only the published V3 stream and its decoder. Recompute the weights
as orbit sizes by enumerating the residual permutation action. Derive
sums from the source values rather than from incoming and read tables.
The small external program uses only the C++ standard library.
"""
from pathlib import Path
from collections import Counter
import argparse,functools,hashlib,io,itertools,json,struct,subprocess,sys,zipfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import d15v3 as dv
if not __debug__:raise SystemExit('assertions required')
PIN=json.loads((HERE/'transport.json').read_bytes())
N=struct.Struct('<Q')

@functools.lru_cache(maxsize=256)
def factors(groups):
    sizes=[]
    for y in dv.ANSWER:
        r=1
        for g in groups:
            r*=len(set(itertools.permutations([y[i] for i in g])))
        sizes.append(r)
    return bytes(sizes)

def widths(case,g,h):
    classes={}
    for i in range(5):
        if i not in h:classes.setdefault((case[i],g[i]),[]).append(i)
    return factors(tuple(tuple(v) for v in classes.values() if len(v)>1))

def emit(case,raw,keys=None):
    f=io.BytesIO(raw)
    k,R,_=dv.header(f,dv.V3)
    assert case==k and R==PIN[case]['scale']
    buf=bytearray()
    index=[]
    prior=bytearray()
    while True:
        sign,body=dv.read_frame(f)
        if not sign:break
        if sign<0:continue
        command=dv.fields(dv.inflate(body[1:],True)[0])[7]
        cuts=iter(())
        if command:
            dropped,pos=dv.one(command,0)
            for _ in range(dropped):_,pos=dv.one(command,pos)
            cuts=iter(command[pos:])
        cols=dv.fields(dv.expand_frame(k,R,body))
        qw=zip(dv.words(cols[9]),dv.words(cols[10]),strict=True)
        jumps=dv.ints(cols[4])
        masks=dv.mask_iter(cols[5],16)
        actions=dv.mask_iter(cols[8],12)
        pos=0
        for tag in cols[2]:
            if tag:
                g=cols[1][pos:pos+5]
                end=pos+6+cols[1][pos+5]
                h=cols[1][pos+6:end]
                pos=end
            if tag==1:
                mask=next(masks)
                pivot=next(cuts,0)
                table=widths(k,g,h)
                total=0;dims=bytearray()
                for j,i in enumerate(dv.bits(mask),1):
                    q,r=next(qw)
                    m=table[i]
                    if j==pivot:
                        assert R%m==0 and 0<q*R+r<=72072*10**12*R
                        total+= (m*(q*R+r)-1)//R
                    elif q>=2:
                        d=q.bit_length()-1
                        assert ((2<<d)-1)*R+r<=72072*10**12*R
                        dims.extend((d,m))
                        total+=m*(q-(1<<d))
                if pivot and total:dims.extend((total.bit_length(),1))
                assert 0<=total<1<<60 and sum(dims[1::2])<=127
                if keys is not None:keys.append(g+h)
                index.append(len(buf))
                prior.append(int(bool(pivot)))
                buf.append(len(dims)//2)
                buf.extend(N.pack(total))
                buf.extend(dims)
            elif tag in (0,4):
                for _ in range(1 if not tag else next(actions).bit_count()):
                    if not next(jumps):next(qw)
            else:assert tag==2
        assert pos==len(cols[1]) and all(next(it,None)==None for it in (cuts,qw,jumps,masks,actions))
    assert not f.read(1)
    return buf,index,prior


def exact(buf,at):
    # Fallback only if the enclosure straddles a power of two.
    n=buf[at]
    target=N.unpack_from(buf,at+1)[0]
    bits=buf[at+9:at+9+n*2]
    items=list(zip(bits[::2],bits[1::2]))
    v=[1]
    for j in range(max(bits[::2],default=0)):
        for d,w in items:
            if d<=j:continue
            u=v+[0]*w
            for i,y in enumerate(v):u[i+w]+=y
            v=u
        v=v[(target&1)::2]
        target//=2
    assert target<len(v) and v[target]>0
    return v[target]

class Product:
    def __init__(self):
        self.lo=self.hi=1
        self.ex=0

    def add(self,l,h,e):
        assert 0<l<=h
        self.lo*=l;self.hi*=h;self.ex+=e
        k=max(0,self.hi.bit_length()-160)
        if k:
            self.lo>>=k;self.hi=(self.hi+(1<<k)-1)>>k;self.ex+=k
        assert self.lo>0

    def finish(self):
        def length(a):return self.ex+(a-1).bit_length()
        assert length(self.lo)==length(self.hi)
        return length(self.lo),self.lo,self.hi,self.ex


def estimate(binary,k,raw,all_cases):
    buf,index,old=emit(k,raw)
    q=subprocess.run([str(binary.resolve())],input=buf,capture_output=True,check=True)
    assert not q.stderr
    z=Product()
    lengths=[0,0]
    fallback=0
    for line,at,prior in zip(q.stdout.splitlines(),index,old,strict=True):
        l,h,e=map(int,line.split())
        assert 0<=l<=h and h and e>=0
        if not l or (l-1).bit_length()!=(h-1).bit_length():
            l=h=exact(buf,at);e=0
            fallback+=1
        lengths[prior]+=e+(h-1).bit_length()
        z.add(l,h,e)
        all_cases.add(l,h,e)
    print('BOUNDS',k,len(index),sum(old),fallback,*lengths,*z.finish(),
          hashlib.sha256(buf).hexdigest(),flush=True)
    return len(index)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,required=True)
    p.add_argument('--zip',type=Path,default=HERE.parent/'EF/upload/private-weights-lean.zip')
    args=p.parse_args()
    desc=Product()
    count=0
    with zipfile.ZipFile(args.zip) as f:
        assert f.read('codec/d15v3.py')==(HERE/'d15v3.py').read_bytes()
        for k in sorted(PIN,key=lambda name:PIN[name]['packed'][0]):
            data=f.read('codec/data/'+k+'.d15v3')
            assert [len(data),hashlib.sha256(data).hexdigest()]==PIN[k]['packed']
            count+=estimate(args.native,k,data,desc)
    assert count==319590
    print('PASS directed product interval',count,*desc.finish())

if __name__=='__main__':main()
