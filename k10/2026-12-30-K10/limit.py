"""The V3 bound on slots is not a bound on the number of distance tokens."""
from pathlib import Path
import sys,io,lzma
if not __debug__:raise SystemExit('Run with assertions enabled')
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ref10 as R
from ref10 import dv
from edge import reject


def frame():
    # 10,923 full masks of 65 bits, plus six bits. All refer to the same slot.
    c=[b'']*11
    c[1]=bytes(10924*6)
    c[2]=b'\4'*10924
    c[3]=bytes(10924)
    c[4]=b'\0'+b'\1'*710000
    c[8]=dv.planes(((1<<65)-1).to_bytes(12,'little')*10923+bytes([63])+bytes(11),12)
    c[9]=b'\1'
    c[10]=bytes(8)
    body=b'\0'+lzma.compress(dv.assemble(c),preset=0)
    return b'D15V3\n50000\n2\n'+dv.line(-len(body))+body+b'0\n'


if __name__=='__main__':
    raw=frame()
    rows=list(dv.frames(io.BytesIO(raw)))
    assert len(rows)==1 and len(dv.fields(rows[0][3])[4])==710001
    reject(lambda:R.convert(raw,'50000','V',1),'reference count')
    print('PASS synthetic V3 transport frame, one slot and 710001 references, K10 refuses it')
