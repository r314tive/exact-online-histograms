"""Deterministic controls for the local arithmetic and the frozen input set."""
from pathlib import Path
import argparse,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import replay as r
from replay import dv as d, B5, C6, R4, need, PIN
import io
import layers


def reject(label,text,probe):
    try:probe()
    except ValueError as exc:
        need(text in str(exc),'wrong rejection',label,str(exc))
        print('REJECT',label)
        return
    raise AssertionError('accepted '+label)


def example(g,act,mask):
    # Two synthetic Q2 frames, not policies. Both Xb rows have 10-1=9.
    # Xb hides the first partial. Erasing the second would conflate them.
    case='32000'
    R=PIN[case]['scale']
    out=[]
    for x,y in [(7,2),(6,3)]:
        raw=d.assemble([d.literal(['b',5,list(g)]),(g+b'\0')*2,
            bytes([0,1,4]),bytes([act]),bytes([0,0]),
            (3<<124).to_bytes(16,'little'),b'',b'',mask.to_bytes(12,'little'),
            d.wplanes([10,x,y,1]),d.wplanes([0]*4)])
        body,stats=d.compact_frame(case,R,raw)
        cols=d.fields(d.inflate(body[1:],True)[0])
        need(stats['Xb']==1 and list(cols[9])==[4,2,1] and cols[7]==b'\0\1','columns')
        need(d.expand_frame(case,R,body)==raw,'synthetic inverse')
        out.append(body)
    a,b=out
    need(a[:-1]==b[:-1] and (a[-1],b[-1])==(2,10),'masked collision')


def controls(data=None,source=None):
    example(bytes(5),0,1<<65)
    example(bytes([2,0,0,0,0]),7,1<<d.SQUARE.index(bytes([4,0,0,0,0])))
    print('PASS two synthetic collisions under a second whole-field erasure')
    reject('fractional quotient','partial divisibility',lambda:R4.solve(9,4,2,30))
    reject('zero mass','partial divisibility',lambda:R4.solve(9,9,1,10))
    reject('absent predecessor','missing initial state',
           lambda:R4.Ledger('50000',1).entry(bytes(5),{}))
    reject('odd factor five','unsupported multiplicity',lambda:layers.plan([2],[5]))
    reject('erase leading bit','leading bit removed',lambda:layers.drop(7,4))
    reject('negative residual','negative residual',lambda:layers.decode(1,1,-1))
    reject('two doubles','bad double',lambda:layers.decode(3,3,0))
    reject('missing ternary residue','invalid ternary residue',lambda:layers.decode(1,1,2))
    reject('stray binary digit','unsupported binary residual',lambda:layers.decode(2,0,1))
    reject('unused upper bit','unconsumed sum',lambda:layers.decode(1,1,8))
    k='50000'
    if data:
        test=r.load_c6(data,k)
        src=C6.convert(test,k,False)[0]
    else:
        with r.archive(source or r.FULL) as z:
            src=z.read('codec/data/'+k+'.d15v3')
        test=C6.convert(src,k,True)[0]
    raw=B5.convert(src,k,True)[0]
    r.validate(k,'b5',raw)
    bad=raw[:-3]+bytes([raw[-3]^1])+raw[-2:]
    reject('one source bit','file mismatch',lambda:r.validate(k,'b5',bad))
    # Even bypassing the precheck, the restored bytes must match V3.
    reject('one bit after bypassing precheck','V3 identity',lambda:B5.convert(bad,k,False))
    reject('wrong case','case or unit',lambda:B5.convert(raw,'41000',False))
    reject('truncated frame','short body',lambda:B5.convert(raw[:-6],k,False))
    reject('trailing byte','trailing bytes',lambda:B5.convert(raw+b'0',k,False))
    reject('incompatible sum','incompatible modulus',lambda:C6.interval(4,6,9,7,5))
    reject('empty box','invalid box',lambda:C6.interval(1,1,0,1,1))
    reject('empty fibre','empty fibre',lambda:C6.interval(1,1,2,2,3))
    reject('large index','bad ordinal',lambda:C6.pack([(2,2)]))
    reject('out of range code','invalid ordinal block',lambda:C6.unpack([3,5],io.BytesIO(b'\x0f')))
    reject('zero cardinality','invalid radix',lambda:C6.unpack([0],io.BytesIO()))
    reject('short suffix','prefix too short',lambda:C6.unpack([257],io.BytesIO(b'\x01')))
    reject('wrong C6 case','case or unit',lambda:C6.convert(test,'32000',False))
    reject('extra C6 byte','trailing conditional data',lambda:C6.convert(test+b'\0',k,False))
    bad2=test[:-3]+bytes([test[-3]^1])+test[-2:]
    reject('C6 tail bit','file mismatch',lambda:r.validate(k,'c6',bad2))
    reject('C6 tail bit after bypassing precheck','V3 identity',lambda:C6.convert(bad2,k,False))
    # Here a nonempty ordinal suffix exists. Move a real low digit.
    k='41000'
    if data:large=r.load_c6(data,k)
    else:
        with r.archive(source or r.FULL) as z:
            large=C6.convert(z.read('codec/data/'+k+'.d15v3'),k,True)[0]
    off=len(large)-r.EXPECTED[k]['c6']['counts']['suffix']
    broken=large[:off]+bytes([large[off]^1])+large[off+1:]
    reject('changed C6 ordinal','V3 identity',lambda:C6.convert(broken,k,False))
    reject('truncated C6 ordinal','prefix too short',lambda:C6.convert(large[:-1],k,False))
    print('PASS 28 adverse checks')


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--zip',type=Path)
    args.add_argument('--data',type=Path)
    opt=args.parse_args()
    base=r.HERE/'data'
    controls(opt.data or (base if not opt.zip and base.is_dir() else None),opt.zip)
