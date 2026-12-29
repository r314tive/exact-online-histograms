"""Round-trip the smallest table and reject local mutations of bytes and residuals."""
from pathlib import Path
from io import BytesIO
import json
import hashlib
import sys
import re
root=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(root/'convert'),str(root/'tools')]
import verify_fold as codec
import pack
sys.path.insert(0,str(root/'codec'))
import unmix

def reject(desc,f,exc=ValueError):
    try:f()
    except exc:
        print('REJECT',desc)
        return
    raise AssertionError('unexpected acceptance '+desc)

def main():
    index=json.loads((root/'convert/reference.json').read_text())
    assert len(index)==7 and sum(x['records'] for x in index.values())==58170602
    assert sum(x['derived'] for x in index.values())==4726107
    name,=[k for k in index if '-50000-' in k]
    ref=index[name]
    def decode(blob):
        stats={}
        result=b''.join(codec.decode(BytesIO(blob),stats))
        assert stats=={k:ref[k] for k in ('derived','records','scale')}
        assert [len(result),hashlib.sha256(result).hexdigest()]==ref['raw']
        return result
    stats={}
    qfile=root/'codec/data/50000.d15v3'
    with qfile.open('rb') as f:raw=b''.join(unmix.decode(f,'50000',stats))
    assert [len(raw),hashlib.sha256(raw).hexdigest()]==ref['raw']
    assert stats=={k:ref[k] for k in ('derived','records')}
    def repack(raw):
        out=BytesIO()
        count=pack.repack(BytesIO(raw),out,'50000',ref)
        assert count==ref['records']
        return out.getvalue()
    data=repack(raw)
    assert decode(data)==raw
    reject('bad format',lambda:decode(b'X'+data[1:]))
    reject('trailing bytes',lambda:decode(data+b'!'))
    reject('malformed varint',lambda:codec.number(bytes([128]*5),0))
    reject('transition used as a residual',lambda:codec.Residual('50000',ref['scale']).recover(b'not a skip'))
    # Alter just an omitted weight. A plain zero-marker encoder would ignore this.
    pos=1
    for row in pack.records(BytesIO(raw)):
        key,_,weight=row.rpartition(b'],"')
        if codec.is_skip(key):
            g,h,y=codec.components(key)
            if sum(g)==7 and codec.SKIP not in h:break
        pos+=len(row)+3
    else:raise AssertionError('no residual weight')
    pos+=len(key)+3
    assert raw[pos:pos+len(weight)]==weight
    changed=raw[:pos]+(b'1' if weight!=b'1' else b'2')+raw[pos+len(weight):]
    reject('altered omitted weight',lambda:repack(changed))
    import repack as q2
    new=BytesIO()
    q2.repack(BytesIO(raw),new,'50000')
    new.seek(0)
    q2.verify(new,'50000')
    reject('orbit encoder changed residual',lambda:q2.repack(BytesIO(changed),BytesIO(),'50000'))
    print('PASS V3 to JSON to V3 and canonical digest')
    print('PASS residual format controls')

if __name__=='__main__':main()
