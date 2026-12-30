"""Lossless reference transform on the frozen J9, U8 and V3 inputs, CPython 3.11+.

Zero means a first occurrence in both alphabets. Number each new value in
order, starting at zero. For a repeat with label a and previous label b,
use 1 + zigzag(a-b-1). The inverse keeps only the last position of each
label. It recovers exactly the old distances iff each reference points
to the most recent occurrence. The encoder checks this premise.
"""
from pathlib import Path
from array import array
import io,lzma,sys,hashlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import d15v3 as dv
MAGIC={'V':b'D15V3\n','U':b'D15U8\n','J':b'D15J9\n'}
MAXREF=710000

def need(ok,msg):
    if not ok:raise ValueError(msg)

def zig(x):return 2*x if x>=0 else -2*x-1

def unzig(n):return -(n//2)-1 if n&1 else n//2


def transform(raw,decoding=False):
    """Frame-local reference column, both streams in canonical unsigned varints."""
    need(type(raw) is bytes,'expected bytes')
    history=array('I')
    last=array('I')
    buf=bytearray()
    b=0
    for i,token in enumerate(dv.ints(raw)):
        need(i<MAXREF,'reference count')
        if not token:
            a=len(last)
            last.append(i)
            buf.append(0)
        elif decoding:
            a=b+1+unzig(token-1)
            need(0<=a<len(last),'unknown label')
            dv.put(buf,i-last[a])
            last[a]=i
        else:
            need(token<=i,'unknown position')
            a=history[i-token]
            need(last[a]==i-token,'reference is not most recent')
            dv.put(buf,1+zig(a-b-1))
            last[a]=i
        if not decoding:history.append(a)
        b=a
    return bytes(buf)


def xz(raw):
    return lzma.compress(raw,format=lzma.FORMAT_XZ,
        filters=[dict(id=lzma.FILTER_LZMA2,preset=6,lc=2,pb=0)])


def rewrite(body,decoding):
    """Keep the original frame if transformation fails to save space."""
    flag=body[0]
    need(0<=flag< (4 if decoding else 2),'flag')
    if decoding and flag<2:return body,0
    raw,tail=dv.inflate(body[1:],True)
    fields=dv.fields(raw)
    if not fields[4] and not decoding:return body,0
    fields[4]=transform(fields[4],decoding)
    converted=dv.assemble(fields)
    code=xz(converted)
    amt=len(body)-1-len(tail)
    if not decoding and len(code)>=amt:return body,0
    if not decoding:
        need(xz(raw)==body[1:1+amt],'XZ byte reproduction unavailable')
    else:
        need(len(code)>amt,'reversal did not restore a larger prefix')
    return bytes([flag^2])+code+tail,1


def convert(data,k,kind,frames,decoding=False):
    """Caller checks original and encoded lengths, digests and case before use."""
    standard=MAGIC[kind]
    packed=b'D15K10'+kind.encode('ascii')+b'\n'
    old,new=(packed,standard) if decoding else (standard,packed)
    inp=io.BytesIO(data)
    case,scale,head=dv.header(inp,old)
    need(case==k and frames>0,'wrong case or frame count')
    result=io.BytesIO()
    result.write(new+head)
    changed=0
    for _ in range(frames):
        n,raw=dv.read_frame(inp)
        need(n!=0,'premature end')
        content,delta=rewrite(raw,decoding)
        changed+=delta
        result.write(dv.line(len(content) if n>0 else -len(content)))
        result.write(content)
    need(inp.read(2)==b'0\n','missing end marker')
    extra=inp.read()
    need(kind!='V' or not extra,'trailing V3 bytes')
    result.write(b'0\n'+extra)
    return result.getvalue(),changed

