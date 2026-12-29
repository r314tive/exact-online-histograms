"""Deterministic small controls for the optional transport coding."""
from io import BytesIO
from pathlib import Path
import sys, json, random
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'codec'))
import d15v3 as v

def rejected(f):
    try:
        f()
    except (ValueError, EOFError, v.lzma.LZMAError):
        return
    raise AssertionError('malformed transport was accepted')

def main():
    if not __debug__:
        raise ValueError('enable assertions')
    rng=random.Random(15)
    for k in range(65):
        values=[0,1,(1<<k)-1,1<<max(0,k-1)]
        values += [rng.getrandbits(n%65) for n in range(301)]
        b,low=v.mantissas(values)
        assert len(b)==len(values)
        assert len(low)==(sum(max(0,w.bit_length()-1) for w in values)+7)//8
        assert list(v.unpack(b,low))==values
        rejected(lambda:list(v.unpack(b,low+b'\0')))
        rejected(lambda:list(v.unpack(b,low[:-1])))
    assert list(v.unpack(b'',b''))==[]
    rejected(lambda:list(v.unpack(b'\x41',b'\0'*8)))
    rejected(lambda:list(v.unpack(b'\x02',b'\x02')))
    rejected(lambda:list(v.unpack(b'\x00',b'\x00')))
    rejected(lambda:v.restore_residues(b'\0'*7,0,1))
    rejected(lambda:v.read_frame(BytesIO(b'0\nx')))
    rejected(lambda:v.read_frame(BytesIO(b'1\n')))
    rejected(lambda:v.read_frame(BytesIO(b'01\nx')))
    packed=json.loads((root/'codec/transport.json').read_text())
    refs=json.loads((root/'codec/q2.json').read_text())
    files=json.loads((root/'codec/verified.json').read_text())
    assert sorted(packed)==sorted(files)==sorted(refs)==list(v.CASES)
    assert sum(o['frames'] for o in packed.values())==37
    for case in v.CASES:
        assert packed[case]['q2']==refs[case]['packed']
        assert packed[case]['packed']==files[case]['packed']
        assert all(packed[case][k]==files[case][k]==refs[case][k] for k in ('raw','records','derived'))
    case='50000'
    blob=(root/'codec/data/50000.d15v3').read_bytes()
    assert [len(blob),v.hexsha(blob)]==packed[case]['packed']
    stream=BytesIO(blob)
    ident,R,_=v.header(stream,v.V3)
    assert ident==case
    _,part=v.read_frame(stream)
    rejected(lambda:v.expand_frame(case,R,b'\x10'+part[1:]))
    rejected(lambda:v.expand_frame(case,R,part[:-1]))
    rejected(lambda:v.expand_frame(case,R,part+b'\0'))
    # No assumption of byte-identical XZ recompression on another system.
    restored=BytesIO()
    result=v.transcode(BytesIO(blob),restored,restore=True)
    again=BytesIO()
    second=v.transcode(BytesIO(restored.getvalue()),again)
    assert result['framed_raw_sha256']==second['framed_raw_sha256']==packed[case]['framed_raw_sha256']
    assert list(v.frames(BytesIO(blob)))[:1][0][3]==list(v.frames(BytesIO(again.getvalue())))[:1][0][3]
    print('PASS transport round trip and negative controls')

if __name__=='__main__':main()
