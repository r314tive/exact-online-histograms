"""Repack one of the seven reference JSON arrays. These witnesses have forced residuals."""
import hashlib
import json
import gzip
import lzma
import math
import sys
import time
from pathlib import Path

# With U the integer checker unit, R = U / (72072 * 10^12).
# R is a common multiple of the remaining denominators.
SCALES = {'22100': 2488320000, '21110': 20155392000, '11111': 518400,
          '50000': 3110400, '41000': 282175488000, '32000': 696570347520000,
          '31100': 967458816000}

def putint(buf,n):
    if n<0: raise ValueError('negative varint')
    while n>=128:
        buf.append((n&127)|128)
        n>>=7
    buf.append(n)

def records(f):
    if f.read(1)!=b'[': raise ValueError('expected JSON array')
    tail=b''
    while chunk:=f.read(1<<20):
        rows=(tail+chunk).split(b'"],')
        tail=rows.pop()
        yield from rows
    if not tail.endswith(b'"]]'):raise ValueError('expected final record')
    yield tail[:-3]

def transpose(data):
    return b''.join(data[i::8] for i in range(8))

def frames(f,R,b):
    stream=records(f)
    while True:
        prefixes, lengths, suffixes, distances, main, tails = (bytearray() for _ in range(6))
        previous=b''
        last={}
        n=0
        scan=False
        for row in stream:
            n+=1
            key,sep,w=row.rpartition(b'],"')
            if not sep or not key.startswith(b'[['): raise ValueError('wrong row')
            l=0
            limit=min(len(key),len(previous))
            while l<limit and key[l]==previous[l]:l+=1
            putint(prefixes,l)
            putint(lengths,len(key)-l)
            suffixes.extend(key[l:])
            previous=key
            if key.startswith(b'[["X",[') and key[-15:-13]==b'-1':
                # The full skip distribution is a forced residual, in the same integer unit.
                if sum(key[7:16:2])==5*48+b and b'-' not in key[19:-15]:
                    w=b'0'
                else:
                    scan=True
            i=last.get(w)
            last[w]=n
            if i is not None:
                putint(distances,n-i)
            else:
                putint(distances,0)
                a,slash,d=w.partition(b'/')
                p=int(a)
                q=int(d) if slash else 1
                canonical=str(p) if q==1 else f'{p}/{q}'
                if p<0 or q<=0 or math.gcd(p,q)!=1 or canonical.encode()!=w:
                    raise ValueError('expected canonical positive fraction')
                scale,res=divmod(10**12*R,q)
                if res: raise ValueError('denominator does not divide the chosen scale')
                whole,tail=divmod(p*scale,R)
                main.extend(whole.to_bytes(8,'little'))
                tails.extend(tail.to_bytes(8,'little'))
            if n==1_000_000:break
        if not n:return
        payload=bytearray()
        putint(payload,n)
        for column in (prefixes,lengths,suffixes,distances):
            putint(payload,len(column))
            payload.extend(column)
        payload.extend(transpose(main))
        payload.extend(transpose(tails))
        yield n,scan,lzma.compress(payload,preset=5)

def encode(f,out,case):
    R=SCALES[case]
    out.write(b'D15F1\n'+case.encode()+b'\n'+str(R).encode()+b'\n')
    count=0
    for n,scan,frame in frames(f,R,{"50000":7,"41000":6}.get(case,5)):
        out.write(str(len(frame) if scan else -len(frame)).encode()+b'\n')
        out.write(frame)
        count+=n
        print(time.strftime('%FT%T%z'),case,count,len(frame),file=sys.stderr,flush=True)
    out.write(b'0\n')
    return count

class CheckedStream:
    """Bind the encoding to the seven known inputs, including the omitted weights."""
    def __init__(self,f):
        self.f=f
        self.h=hashlib.sha256()
        self.n=0

    def read(self,n):
        data=self.f.read(n)
        self.h.update(data)
        self.n+=len(data)
        return data

def repack(f,out,case,reference):
    if reference['scale']!=SCALES[case]:raise ValueError('wrong table scale')
    stream=CheckedStream(f)
    count=encode(stream,out,case)
    if [stream.n,stream.h.hexdigest()]!=reference['raw'] or count!=reference['records']:
        raise ValueError('input differs from the reference witness')
    return count

if __name__=='__main__':
    if len(sys.argv)!=4:
        raise SystemExit('usage: pack.py CASE INPUT.json[.gz] OUTPUT.d15f')
    case,src,dst=sys.argv[1:]
    if case not in SCALES:raise ValueError('unknown start')
    index=Path(__file__).resolve().parents[1]/'convert/reference.json'
    reference,=[d for name,d in json.loads(index.read_text()).items() if name.split('-')[1]==case]
    path=Path(dst)
    with (gzip.open(src,'rb') if src.endswith('.gz') else open(src,'rb')) as f:
        out=path.open('xb')
        try:
            with out:
                count=repack(f,out,case,reference)
        except BaseException:
            path.unlink()
            raise
        print('encoded',case,count,'records')
