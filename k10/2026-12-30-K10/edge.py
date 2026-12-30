"""Independent finite oracles and boundary checks for ref10. No writes or Lean."""
import io,lzma,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ref10 as R
from ref10 import dv
if not __debug__:raise SystemExit('Run with assertions enabled')


def wire(x):
    return bytes([x]) if x<128 else bytes([128+x%128])+wire(x//128)


def reject(call,msg):
    try:call()
    except ValueError as e:
        assert msg in str(e),(msg,str(e))
    else:raise AssertionError(('unexpected acceptance',msg))


def children(word):
    # A restricted-growth word names its equivalence classes in order of birth.
    n=len(word)
    yield 0,0,word+(1+max(word,default=-1),)
    for a in sorted(set(word)):
        d=1+word[::-1].index(a)
        gap=a-word[-1]
        z=2*gap-1 if gap>0 else 2*(1-gap)
        assert 1<=d<=n and 1<=z<=2*n
        yield d,z,word+(a,)


def exhaustive():
    todo=[((),b'',b'')]
    fresh=valid=invalid=0
    while todo:
        word,ds,zs=todo.pop()
        assert R.transform(ds)==zs and R.transform(zs,True)==ds
        fresh+=1
        if len(word)==8:continue
        row=list(children(word))
        assert len(row)==len(set(d for d,_,_ in row))==len(set(z for _,z,_ in row))
        todo.extend((v,ds+wire(d),zs+wire(z)) for d,z,v in row)
        for inverse,prefix,possible in ((False,ds,{d:z for d,z,_ in row}),(True,zs,{z:d for d,z,_ in row})):
            for a in range(2*len(word)+3):
                if a in possible:
                    valid+=1
                    continue
                try:R.transform(prefix+wire(a),inverse)
                except ValueError:invalid+=1
                else:raise AssertionError((word,a,inverse))
    assert fresh==5296 and valid==2*(fresh-1)
    print('PASS restricted-growth prefixes',fresh,'valid single steps',valid,'invalid',invalid)


def old(stale,partial):
    cols=[b'']*11
    cols[0]=b''.join(dv.literal(['b',j,[0]*5]) for j in range(3))
    cols[2]=bytes(3)
    cols[4]=bytes([0,1,2 if stale else 1])
    cols[9]=bytes([1])
    cols[10]=bytes(8)
    if partial:
        cols[1]=bytes(6)
        cols[2]=b'\1'+cols[2]
        cols[5]=b'\1'+bytes(15)
        cols[9]+=b'\1'
    body=b'\0'+lzma.compress(dv.assemble(cols),preset=0)
    return b'D15V3\n50000\n2\n'+dv.line(len(body) if partial else -len(body))+body+b'0\n'


def stale():
    for partial in (False,True):
        raw=old(True,partial)
        accepted=list(dv.frames(io.BytesIO(raw)))
        other=list(dv.frames(io.BytesIO(old(False,partial))))
        assert len(accepted)==len(other)==1
        a,b=dv.fields(accepted[0][3]),dv.fields(other[0][3])
        assert a[4]==bytes([0,1,2]) and b[4]==bytes([0,1,1])
        a[4]=b[4]
        assert a==b
        reject(lambda:R.convert(raw,'50000','V',1),'not most recent')
    assert R.transform(b'\0\1\1')==bytes([0,2,2])
    print('PASS both V3 signs allow a stale distance. K10 transformation refuses it.')


def bounds():
    for x,err in ((b'\x80\0','overlong'),(b'\x80'*3,'truncated'),(b'\x80'*10,'overflow'),
                  (wire(1<<64),'overlong')):
        for d in (True,False):reject(lambda:R.transform(x,d),err)
    reject(lambda:R.transform(memoryview(b'\x80').cast('b')),'expected bytes')
    reject(lambda:R.transform(b'\1'),'unknown position')
    reject(lambda:R.transform(b'\1',True),'unknown label')
    reject(lambda:R.rewrite(b'\4',True),'flag')
    reject(lambda:R.rewrite(b'\2',False),'flag')
    assert R.transform(b'\0\0\2')==b'\0\0\4' and R.transform(b'\0\0\2',True)==b'\0\0\1'
    for n in (63,64,127,128,8191,8192,16383,16384,709999):
        d=bytes(n)+wire(n)
        z=bytes(n)+wire(2*n)
        assert R.transform(d)==z and R.transform(z,True)==d
    assert len(bytes(64)+wire(128))==66
    for d in (True,False):reject(lambda:R.transform(bytes(710001),d),'reference count')
    print('PASS varint, size, range, flag and 710000-token limits including the sharp 1419998')


def ambiguity():
    src=bytes(47)
    a,b=[lzma.compress(src,filters=[dict(id=lzma.FILTER_LZMA2,dict_size=x)]) for x in (4096,8192)]
    assert a!=b and dv.inflate(a,True)==dv.inflate(b,True)==(src,b'')
    print('PASS distinct XZ prefixes with the same decoded data. File identity needs a separate check.')


if __name__=='__main__':
    exhaustive()
    stale()
    bounds()
    ambiguity()
