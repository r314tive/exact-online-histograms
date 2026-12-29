"""Lossless representation of the seven D15 witnesses, using their tied read coordinates."""
from functools import lru_cache
from itertools import combinations_with_replacement,groupby
from pathlib import Path
import math,lzma,sys,struct,json,hashlib,time,resource
HERE=Path(__file__).resolve().parent
KIT=HERE.parent
sys.path.insert(0,str(KIT/'convert'))
import verify_fold as base
from verify_fold import need
META=json.loads((KIT/'convert/reference.json').read_text())
NAMES={k.split('-')[1]:k for k in META}
LITERAL,PARTIAL,FORCED,READ,ORBIT=range(5)
WIDTH=(0,16,16,4,12)
XSTART=b'[["X",['
VALUES=b'01234567'
SKIP=5
def increases(z,a):
    return z[:a]+bytes([z[a]+1])+z[a+1:]
def counts(j):
    return sorted(bytes(t.count(i) for i in range(5)) for t in combinations_with_replacement(range(5),j))
ANSWER=counts(5)
ORD={y:i for i,y in enumerate(ANSWER)}
BASE4=counts(4)
SPREAD=[z for z in BASE4 if max(z)==1]
SQUARE=[z for z in BASE4 if max(z)>1]
IDX={z:i for i,z in enumerate(SQUARE)}
FIVE=[(a,increases(z,a)) for a in range(5) for z in SPREAD]
TINY={v:i for i,v in enumerate(FIVE)}
ROWTYPE={}
for a in range(5):
    for z in BASE4:
        ROWTYPE[a,increases(z,a)]=ORBIT if max(z)>1 else READ
def digits(t):
    return b','.join(b'-1' if n==SKIP else bytes([48+n]) for n in t)
END={y:b',['+b','.join(bytes([48+j]) for j in y)+b']' for y in ANSWER}
# g may contain 5, unlike an encoded skip in h.
@lru_cache(maxsize=1024)
def head(g):
    return XSTART+b','.join(bytes([48+j]) for j in g)+b'],['
@lru_cache(maxsize=4096)
def tail(h,a):
    return digits(h+bytes([a]))+b']'
def key(g,h,a,y):return head(g)+tail(h,a)+END[y]
@lru_cache(maxsize=256)
def history(s):
    return s.replace(b'-1',b'5')[::2].translate(base.DIGITS)
def group(c,g,h):
    # The stabilizer of (c,g,h) permutes unobserved, equally labelled coordinates only.
    unclaimed={}
    for i in range(5):
        if i not in h:unclaimed.setdefault((c[i],g[i]),[]).append(i)
    return tuple(tuple(v) for v in unclaimed.values() if len(v)>1)
def minimal(x,blocks):
    z=list(x)
    for block in blocks:
        if len(block)>1:
            for i,v in zip(block,sorted(x[j] for j in block)):z[i]=v
    return bytes(z)
@lru_cache(maxsize=64)
def table(blocks):
    # For every permitted action, retain precisely the increasing answer representatives
    # for the subgroup also fixing that action. Then erase the new letter and reduce.
    reduce={}
    images=[]
    for a in range(5):
        slot=[]
        if all(a not in b[1:] for b in blocks):
            fixed=tuple(tuple(i for i in b if i!=a) for b in blocks)
            for z in SQUARE:
                y=increases(z,a)
                if minimal(y,fixed)!=y:continue
                i=IDX[minimal(z,blocks)]
                reduce[a,y]=i
                slot.append((i,y))
        images.append(tuple(slot))
    return reduce,tuple(images)
def indexes(bits):
    while bits:
        low=bits&-bits
        yield low.bit_length()-1
        bits-=low
def tied(table,actions,values):
    images=table[1]
    for a in indexes(actions):
        for i,y in images[a]:
            if i in values:yield a,y,values[i]
def combine(c,tag,g,h,records):
    if tag==ORBIT:
        singles=[(a,y,w) for a,y,w in records if (a,y) in TINY]
        need(records==sorted(records),'mixed group out of order')
        records=[(a,y,w) for a,y,w in records if (a,y) not in TINY]
        t=table(group(c,g,h))
        support=acts=0;values={}
        for a,y,w in records:
            i=t[0][a,y]
            support|=1<<i
            acts|=1<<a
            need(values.setdefault(i,w)==w,'orbit weights disagree')
        need(list(tied(t,acts,values))==records,'incomplete action or unstable ordering')
        nums=[TINY[a,y] for a,y,_ in singles]
        need(nums==sorted(set(nums)),'unsorted short rows')
        return acts,support|(sum(1<<j for j in nums)<<65),[values[i] for i in indexes(support)]+[w for _,_,w in singles]
    if tag==READ:
        nums=[TINY[a,y] for a,y,_ in records]
    else:
        nums=[ORD[y] for _,y,_ in records]
    need(nums==sorted(set(nums)),'group not strictly increasing')
    return 0,sum(1<<i for i in nums),([] if tag==FORCED else [w for _,_,w in records])
def literalgroups(f,R):
    while k:=int(f.readline()):
        payload=lzma.decompress(f.read(abs(k)),memlimit=128<<20)
        yield from base.rows(payload,R,False)
    need(not f.read(1),'amount of input')
def bundled(case,source):
    name=NAMES[case]
    ref=META[name]
    c=bytes(map(int,case))
    n=0
    from io import BytesIO
    with BytesIO(source) as f:
        f.seek(0);need(f.readline()==b'D15F1\n' and f.readline()==case.encode()+b'\n' and int(f.readline())==ref['scale'],'source header')
        current=None;L=[]
        for k,w in literalgroups(f,ref['scale']):
            n+=1
            if not k.startswith(XSTART):
                if L:
                    yield (*current,len(L),*combine(c,*current,L))
                    L=[];current=None
                need(w>0 and b'\n' not in k,'literal')
                yield LITERAL,k,b'',1,0,0,[w]
                continue
            g=k[7:16:2].translate(base.DIGITS)
            hh=history(k[19:-13])
            a=hh[-1]; h=hh[:-1]
            y=k[-10:-1:2].translate(base.DIGITS)
            need(key(g,h,a,y)==k,'noncanonical key')
            tag=(PARTIAL if w else FORCED) if a==SKIP else ORBIT
            now=(tag,g,h)
            if now!=current:
                if L:yield (*current,len(L),*combine(c,*current,L))
                current=now;L=[]
            L.append((a,y,w))
        if L:yield (*current,len(L),*combine(c,*current,L))
        need(n==ref['records'],'source count')
def varint(buf,n):
    need(n>=0,'negative integer')
    while n>127:buf.append((n&127)|128);n>>=7
    buf.append(n)
def planes(buf,size=8):
    need(len(buf)%size==0,'bad plane count')
    return b''.join(buf[i::size] for i in range(size))
def unplanes(buf,size=8):
    need(len(buf)%size==0,'bad plane count')
    n=len(buf)//size
    r=bytearray(len(buf))
    for i in range(size):r[i::size]=buf[i*n:(i+1)*n]
    return bytes(r)
HEADER=struct.Struct('<11I')
class Encoder:
    def __init__(self,R,archive):
        self.archive=archive
        self.hits=0
        self.R=R
        self.lits,self.groups,self.types,self.actions,self.dists,self.whole,self.rest=(bytearray() for _ in range(7))
        self.masks=[bytearray() for _ in WIDTH]
        self.last={}
        self.n=self.nw=self.shared=0
        self.part=False
    def add(self,tag,g,h,n,acts,bits,vs):
        self.n+=n
        self.types.append(tag)
        if tag==LITERAL:self.lits.extend(g+b'\n')
        else:
            self.groups.extend(g);self.groups.append(len(h));self.groups.extend(h)
            if tag==PARTIAL:self.part=True
            if tag==ORBIT:
                t=(g,h)
                seed=bits&((1<<65)-1)
                k=seed.bit_count()
                if k:
                    new=seed,vs[:k]
                    if t in self.archive:
                        self.hits+=1
                        need(new==self.archive[t],'changed orbit weights across runs')
                        acts|=32
                        bits-=seed
                        vs=vs[k:]
                    else:self.archive[t]=new
                self.actions.append(acts)
            self.masks[tag].extend(bits.to_bytes(WIDTH[tag],'little'))
        for w in vs:
            need(w>0,'nonpositive stored weight')
            self.nw+=1
            if tag!=PARTIAL:
                self.shared+=1
                last=self.last.get(w)
                self.last[w]=self.shared
                varint(self.dists,0 if last is None else self.shared-last)
                if last is not None:continue
            q,r=divmod(w,self.R)
            self.whole.extend(q.to_bytes(8,'little'))
            self.rest.extend(r.to_bytes(8,'little'))
    def payload(self):
        cols=[self.lits,self.groups,self.types,self.actions,self.dists]
        cols.extend(planes(self.masks[i],WIDTH[i]) for i in range(1,5))
        cols.extend([planes(self.whole),planes(self.rest)])
        return HEADER.pack(*map(len,cols))+b''.join(cols)
def encode(case,dest,source):
    ref=META[NAMES[case]]
    R=ref['scale']
    from contextlib import nullcontext
    with nullcontext(dest) as f:
        f.write(b'D15Q2\n'+case.encode()+b'\n'+str(R).encode()+b'\n')
        def send(e):
            nonlocal total
            payload=e.payload()
            blob=lzma.compress(payload,preset=6)
            f.write(str(len(blob) if e.part else -len(blob)).encode()+b'\n')
            f.write(blob)
            total+=e.n
            print(case,'frame',total,e.n,'slots',e.nw,'fresh',len(e.whole)//8,'size',len(blob),'raw',len(payload),'cache',len(archive),'hits',e.hits,flush=True)
        total=0
        archive={}
        e=Encoder(R,archive)
        for seg in bundled(case,source):
            e.add(*seg)
            if e.nw>=700000 or e.n>=5_000_000:
                send(e);e=Encoder(R,archive)
        if e.n:send(e)
        f.write(b'0\n')
        need(total==ref['records'],'input count')
    print(case,'bytes',dest.tell(),'of',ref['packed'][0],flush=True)

