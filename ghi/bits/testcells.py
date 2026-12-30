"""Independent explicit ranks on small inputs plus exact controls for J9."""
from pathlib import Path
from collections import defaultdict
from itertools import product
from math import comb,prod
import argparse,io,random,subprocess,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cells as C
from shared import dv,need,digest
from cells import ROW,ITEM,U
import replay

def number(f):
    n=U.unpack(f.read(8))[0]
    x=f.read(n)
    need(n==len(x),'truncated integer')
    return int.from_bytes(x,'little')


def order(box,values):
    # A direct sort of every solution. Equal-weight subset order is
    # increasing binary mask at fixed cardinality.
    levels=defaultdict(list)
    for (a,d),v in zip(box,values,strict=True):
        scale=(a&-a).bit_length()-1
        for bit in range(d):
            levels[bit+scale].append((a>>scale,(v>>bit)&1))
    out=[]
    for level in sorted(levels):
        pairs=levels[level]
        def index(seq):
            return sum(value<<i for i,value in enumerate(seq))
        out.append(sum(a*x for a,x in pairs))
        if len(box)<=3:out.append(index(v for _,v in pairs))
        else:
            single=index(v for a,v in pairs if a==1)
            triple=index(v for a,v in pairs if a==3)
            out.extend((triple.bit_count(),single,triple))
    return tuple(out)


def enumerate_box(box):
    rows=defaultdict(list)
    for vector in product(*(range(1<<d) for a,d in box)):
        total=sum(v*a for v,(a,d) in zip(vector,box,strict=True))
        rows[total].append(vector)
    for total,all_values in rows.items():
        for j,vector in enumerate(sorted(all_values,key=lambda v:order(box,v))):
            yield box,vector,total,len(all_values),j


def verify(binary,items):
    send=bytearray(U.pack(len(items)))
    receive=send.copy()
    expected=bytearray()
    position=1;code=0
    sum_bits=0
    for box,vector,total,card,index in items:
        header=ROW.pack(len(box),0,total)
        send.extend(header);receive.extend(header)
        for (a,d),v in zip(box,vector,strict=True):
            send.extend(ITEM.pack(a,d,v))
            receive.extend((a,d));expected.extend(U.pack(v))
        position*=card;code=code*card+index
        sum_bits+=(card-1).bit_length()
    f=io.BytesIO(C.native(binary,'test',send))
    for _,_,_,expected_count,expected_rank in items:
        need((number(f),number(f))==(expected_count,expected_rank),'explicit ordering')
    bits=(position-1).bit_length()
    end=C.CARDS.pack(len(items),0,sum_bits,0,bits)
    need(f.read(C.CARDS.size)==end and number(f)==position,'count and product')
    data=code.to_bytes((bits+7)//8,'little')
    need(f.read()==data,'code integer')
    g=io.BytesIO(C.native(binary,'decode',receive+data))
    need(g.read(C.CARDS.size)==end and number(g)==position and g.read()==expected,'decoded vector')


def exhaustive(binary):
    sets=[[],[(1,1)]*9,[(3,1)]*5,[(1,1),(3,2),(4,2),(24,2),(1,3)],
          [(20,3),(30,4),(1,4)],[(1,2),(6,2),(2,2),(3,1),(4,1),(8,1)],
          [(1,5),(2,4)],[(24,3),(3,2),(4,2),(12,2)],[(1,1)]*3]
    rng=random.Random(25758249)
    for _ in range(90):
        row=[]
        while sum(d for a,d in row)<8:
            row.append((rng.choice((1,2,3,4,6,8,12,24)),rng.randrange(1,4)))
        sets.append(row)
    samples=0;fibres=0
    for box in sets:
        items=list(enumerate_box(box))
        verify(binary,items)
        samples+=len(items)
        fibres+=len(set(e[2] for e in items))
    print('PASS explicit ranks, products and bytes',len(sets),fibres,samples)
    # Large multiplicities stress all 128-bit combinatorial branches.
    for n in (64,70,126,127):
        for a in (1,3,24):
            k=n//2
            y=[0]*(n-k)+[1]*k
            choices=comb(n,k)
            verify(binary,[([(a,1)]*n,y,a*k,choices,choices-1)])
    for d in (1,2,27,42,55,59):
        u=(1<<d)-1
        verify(binary,[([(1,d)]*2,(u,0),u,u+1,0)])
    print('PASS terminal carry, field and subset extremes')


def corrupt(binary,raw):
    def failed(label,mode,data):
        t=subprocess.run([str(binary.resolve()),mode],input=data,capture_output=True)
        need(t.returncode==2 and t.stderr.startswith(b'cells:'),'bad failure',label)
        print('REJECT',label)
    row=U.pack(1)+ROW.pack(3,0,1)+bytes([1,1])*3
    for desc,data in [('short',row),('long',row+b'\0\0'),('rank',row+b'\x03'),
                      ('padding',row+b'\x80'),('empty',U.pack(1)+ROW.pack(0,0,1)),
                      ('coefficient',row[:-2]+bytes([0,1,0])),
                      ('overwide',row[:-2]+bytes([24,60,0]))]:
        failed(desc,'decode',data)
    for desc,x in [('digit',2),('parity',0)]:
        failed(desc,'encode',U.pack(1)+ROW.pack(1,0,1)+ITEM.pack(1,1,x))
    def bad(label,data,msg):
        try:C.convert(data,'50000',binary,False)
        except ValueError as exc:
            need(msg in str(exc),'wrong rejection',label,str(exc))
            print('REJECT',label);return
        raise AssertionError('accepted '+label)
    new,meta,mod=C.convert(raw,'50000',binary,True)
    bad('code suffix shortened',new[:-1],'truncated input')
    bad('code suffix extended',new+b'\0','trailing input')
    n=(meta['joint']+7)//8
    bad('invalid mixed radix integer',new[:-n]+b'\xff'*n,'noncanonical code')
    other=bytearray(new)
    other[-n]^=1
    bad('valid different index',bytes(other),'V3 identity')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,required=True)
    p.add_argument('--zip',type=Path)
    opt=p.parse_args()
    exhaustive(opt.native)
    if (HERE/'j9').is_dir():
        raw=C.convert((HERE/'j9/50000.d15j9').read_bytes(),'50000',opt.native,False)[0]
    else:
        with replay.archive(opt.zip or replay.FULL) as ar:
            raw=ar.read('codec/data/50000.d15v3')
    corrupt(opt.native,raw)
    print('PASS 13 adverse checks')


if __name__=='__main__':main()
