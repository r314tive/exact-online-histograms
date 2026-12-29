"""Decode the D15F certificate stream. The proof checker consumes reconstructed canonical JSON."""
import argparse
import hashlib
import json
import lzma
import math
import struct
import sys
from pathlib import Path

def need(ok,message):
    if not ok: raise ValueError(message)

def number(data,pos):
    value=0
    for shift in range(0,35,7):
        byte=data[pos]
        pos+=1
        value|=(byte&127)<<shift
        if byte<128:return value,pos
    raise ValueError('bad varint')

def integers(data):
    pos=0
    while pos<len(data):
        value,pos=number(data,pos)
        yield value

def words(planes):
    n=len(planes)//8
    block=bytearray(len(planes))
    for j in range(8):
        block[j::8]=planes[j*n:(j+1)*n]
    return struct.iter_unpack('<Q',block)

def canonical(v,den):
    g=math.gcd(v,den)
    n,d=v//g,den//g
    return (str(n) if d==1 else f'{n}/{d}').encode()

def weights(planes,R,text):
    need(len(planes)%16==0,'bad weights')
    half=len(planes)//2
    for (a,),(r,) in zip(words(planes[:half]),words(planes[half:]),strict=True):
        need(r<R,'residue outside range')
        v=a*R+r
        den=(10**12)*R
        yield (canonical(v,den) if v else b'') if text else v

def rows(payload,R,text):
    count,pos=number(payload,0)
    need(1<=count<=1_000_000,'bad row count')
    cols=[]
    for _ in range(4):
        size,pos=number(payload,pos)
        need(pos+size<=len(payload),'truncated column')
        cols.append(payload[pos:pos+size])
        pos+=size
    a,b,suffix,d=cols
    fresh=weights(payload[pos:],R,text)
    key=b''
    values=[]
    pos=0
    for common,size,delta in zip(integers(a),integers(b),integers(d),strict=True):
        need(common<=len(key) and pos+size<=len(suffix) and delta<=len(values),'bad row')
        key=key[:common]+suffix[pos:pos+size]
        pos+=size
        w=values[-delta] if delta else next(fresh)
        values.append(w)
        yield key,w
    need(len(values)==count and pos==len(suffix) and next(fresh,None) is None,'unconsumed column data')

from functools import lru_cache
from itertools import permutations, product, combinations_with_replacement

DIGITS=bytes.maketrans(b'01234567',bytes(range(8)))
SKIP=5
STEP=128
LANE=(1<<STEP)-1
ANSWERS=[bytes(t.count(i) for i in range(5)) for t in combinations_with_replacement(range(5),5)]
SHIFT={y:STEP*i for i,y in enumerate(ANSWERS)}

def is_skip(key):
    return key.startswith(b'[["X",[') and key[-15:-13]==b'-1'

def components(key):
    # Canonical X keys are [["X",[g0,...,g4],[h0,...,-1],[y0,...,y4]
    # with unit decimal digits, and -1 for a skipped letter.
    g=key[7:16:2].translate(DIGITS)
    h=key[19:-13].replace(b'-1',b'5')[::2].translate(DIGITS)
    y=key[-10:-1:2].translate(DIGITS)
    need(len(g)==5 and max(g)<=7 and h and len(h)<=5 and h[-1]==SKIP and max(h)<=SKIP and y in SHIFT,'malformed X key')
    return g,h[:-1],y

def renamed(g,inv):
    return bytes(g[i] for i in inv)

@lru_cache(maxsize=1024)
def subcounts(g):
    return [(bytes(x),math.prod(math.comb(a,b) for a,b in zip(g,x)))
            for x in product(*(range(d+1) for d in g))]

@lru_cache(maxsize=1024)
def subwords(h):
    return list(map(bytes,product(*((a,SKIP) for a in h))))

class Residual:
    """Recover a fully informed skip entry by subtracting all partial occupancies."""
    def __init__(self,case,R):
        self.c=bytes(map(int,case))
        self.b={'50000':7,'41000':6}.get(case,5)
        self.den=10**12*R
        self.unit=72072*self.den
        need(self.unit<1<<108,'scale exceeds bound')
        self.rows={}
        self.group=[]
        for p in permutations(range(5)):
            inv=tuple(p.index(i) for i in range(5))
            if renamed(self.c,inv)!=self.c:continue
            move=bytes.maketrans(bytes(range(5)),bytes(p))
            shift={y:SHIFT[renamed(y,inv)] for y in ANSWERS}
            self.group.append((inv,move,shift))
        self.key=None
        self.current=None
        self.count=0

    def add(self,key,v):
        if not is_skip(key):return
        g,h,y=components(key)
        if sum(g)==self.b and SKIP not in h:
            need(v==0,'expected residual marker')
            return
        need(0<v<=self.unit,'partial skip weight')
        if self.key!=(g,h):
            self.images=[(renamed(g,inv)+h.translate(move),shift) for inv,move,shift in self.group]
            self.key=(g,h)
        for k,shift in self.images:
            i=shift[y]
            old=self.rows.get(k,0)
            a=(old>>i)&LANE
            if not a:self.rows[k]=old|(v<<i)
            else:need(a==v,'non-equivariant partial entry')

    def recover(self,key):
        need(is_skip(key),'unexpected residual')
        g,h,y=components(key)
        need(sum(g)==self.b and SKIP not in h,'not fully informed')
        if self.current!=(g,h):
            # At most 511 partial copies. No carry between 128-bit lanes.
            a=0
            for b,m in subcounts(g):
                t=sum(self.rows.get(b+r,0) for r in subwords(h))
                a+=m*t
            need(g+h not in self.rows and self.b+len(h)<=9,'unexpected partial key')
            self.used=a
            self.z=tuple(i+j+h.count(k) for k,(i,j) in enumerate(zip(self.c,g)))
            self.factor,r=divmod(self.unit,math.comb(sum(self.z)+1,5))
            need(not r,'nonintegral factor')
            self.current=(g,h)
        n=math.prod(math.comb(a,b) for a,b in zip(self.z,y))
        if min(y):n+=math.prod(sorted(self.z)[:4])
        value=n*self.factor-((self.used>>SHIFT[y])&LANE)
        need(0<value<=self.unit,'invalid residual')
        self.count+=1
        return value

def frames(f,R,only_partial):
    while True:
        size=int(f.readline())
        if size==0:return
        need(abs(size)<=200_000_000,'invalid frame length')
        if only_partial and size<0:
            f.seek(-size,1)
            continue
        data=f.read(abs(size))
        need(len(data)==abs(size),'truncated frame')
        yield from rows(lzma.decompress(data,memlimit=128<<20),R,not only_partial)

def decode(f,stats):
    need(f.readline()==b'D15F1\n','bad format')
    case=f.readline().decode('ascii').strip()
    need(case in ('50000','41000','32000','31100','22100','21110','11111'),'case')
    R=int(f.readline())
    need(0<R<2**64,'bad scale')
    stats.update(scale=R,records=0)
    residual=Residual(case,R)
    start=f.tell()
    for key,v in frames(f,R,True):
        residual.add(key,v)
    f.seek(start)
    buf=bytearray(b'[')
    for key,w in frames(f,R,False):
        if not w:w=canonical(residual.recover(key),residual.den)
        if stats['records']:buf.append(44)
        stats['records']+=1
        buf.extend(key+b'],"'+w+b'"]')
        if len(buf)>=1<<20:
            yield buf
            buf=bytearray()
    stats['derived']=residual.count
    need(not f.read(1),'trailing bytes')
    buf.append(93)
    yield buf


def check(path,reference,output=False,compare=None):
    stats={}
    with path.open('rb') as f:
        h=hashlib.file_digest(f,'sha256').hexdigest()
        n=path.stat().st_size
        if 'packed' in reference:need([n,h]==reference['packed'],f'{path.name}: packed digest')
        f.seek(0)
        size=0
        digest=hashlib.sha256()
        for block in decode(f,stats):
            digest.update(block)
            size+=len(block)
            if compare is not None:need(compare.read(len(block))==block,'JSON bytes differ')
            if output:sys.stdout.buffer.write(block)
        if compare is not None:need(not compare.read(1),'JSON bytes left')
    stats.update(packed=[n,h],raw=[size,digest.hexdigest()])
    for k,v in reference.items():need(stats[k]==v,f'{path.name}: {k} mismatch')
    print('PASS',path.name,stats['records'],size,digest.hexdigest(),file=sys.stderr,flush=True)
    return stats

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    records=json.loads((root/'reference.json').read_text())
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path,help='external directory with earlier D15F1 witnesses. Use codec/unmix.py for V3.')
    parser.add_argument('--stdout',choices=records,help='decode only this file, writing JSON to stdout')
    args=parser.parse_args()
    for name in ([args.stdout] if args.stdout else records):
        check(args.directory/name,records[name],bool(args.stdout))
