"""Two synthetic counterexamples from the independent reviews.
The frames exercise scalar equations and are not sampling policies.
"""
from pathlib import Path
import io,sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cells as C
from shared import need,dv as d,PIN
CASE='50000'
R=PIN[CASE]['scale']
g=bytes([7,0,0,0,0])
zero=g+b'\0'
child=g+b'\1\0'
B=d.literal(['b',7,list(g)])
orbit=(1<<65).to_bytes(12,'little')

def mask(*args):
    return sum(1<<j for j in args).to_bytes(16,'little')

def planes(*items):
    return bytes(v for col in zip(*items,strict=True) for v in col)

def form(text,keys,tags,arcs,dist,part,weights):
    raw=d.assemble([text,keys,bytes(tags),bytes(arcs),bytes(dist),part,b'',b'',
                    planes(*([orbit]*len(arcs))),d.wplanes([v//R for v in weights]),d.wplanes([v%R for v in weights])])
    body,_=d.compact_frame(CASE,R,raw)
    need(d.expand_frame(CASE,R,body)==raw,'local inverse')
    return body

def column(body):
    return d.fields(d.inflate(body[1:],True)[0])

def endpoints(body):
    columns=d.fields(d.expand_frame(CASE,R,body))
    return list(d.words(columns[9]))

def address(binary):
    def witness(x,y):
        return form(B,zero+zero,[0,4,1],[0],[0,0],mask(76,125),[9*R,4*R,x*R,y*R])
    a=witness(3,2)
    b=witness(2,3)
    need(column(a)[7]==b'\0\1' and column(b)[7]==b'\0\2','different choices')
    flipped=a[:-1]+bytes([a[-1]^32])
    need(endpoints(flipped)==endpoints(b)==[9,4,2,3],'altered assignment')
    need(flipped!=b and column(flipped)[7]==column(a)[7],'immutable selector')
    vals=[]
    for body in (a,flipped):
        book=C.Joint(CASE,R)
        book.frame(body,True,True)
        # Compare exactly the index, rather than a canonical encoding
        # of the underlying independent input.
        record=io.BytesIO(C.native(binary,'test',book.packet(True)))
        width=C.U.unpack(record.read(8))[0]
        need(int.from_bytes(record.read(width),'little')==2,'cardinality')
        width=C.U.unpack(record.read(8))[0]
        vals.append(int.from_bytes(record.read(width),'little'))
    need(sorted(vals)==[0,1],'ranks')
    print('PASS two valid assignments with the same address, only one chooses it on recompression')

def mismatch():
    single=d.ANSWER.index(bytes([5,0,0,0,0]))
    four=d.ANSWER.index(bytes([4,1,0,0,0]))
    a=form(B,zero+child+zero+child,[0,4,4,1,1],[0,0],[0,0,0],planes(mask(single),mask(four,single)),
           [30*R+1,10*R+1,R,20*R,2*R,R+1])
    b=form(b'',zero,[4],[0],[0],b'',[4*R])
    need(column(a)[7]==b'\0\1\2','two selectors')
    book=C.Joint(CASE,R)
    book.frame(a,True,True);book.frame(b,False,True)
    try:book.packet(True)
    except ValueError as exc:need('local/global disagreement' in str(exc),'wrong rejection')
    else:raise AssertionError('cross-frame disagreement accepted')
    print('REJECT incompatible local and global read totals on two individually valid frames')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,required=True)
    arg=p.parse_args()
    address(arg.native)
    mismatch()
