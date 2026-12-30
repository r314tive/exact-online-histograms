"""Read the seven K10U streams without importing k10.py, ref10.py or d15v3.py.
Reconstruct the original U8 identity, nearest-reference invariant and size ledger.
"""
from pathlib import Path
from array import array
from collections import Counter
import hashlib,io,json,lzma,struct,sys
D=Path(__file__).resolve().parent
if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use CPython 3.11+ with assertions')
INDEX=json.loads((D/'k10.json').read_bytes())
U8=json.loads((D/'u8.json').read_bytes())
ROWS=json.loads((D/'transport.json').read_bytes())


def identity(data):
    return [len(data),hashlib.sha256(data).hexdigest()]


def read(raw):
    value=shift=0
    for b in raw:
        value+=(b%128)<<shift
        if b<128:
            assert not shift or b!=0
            yield value
            value=shift=0
        else:
            shift+=7
            assert shift<=14
    assert shift==0


def put(dst,x):
    assert 0<=x<1<<21
    if x>=128:
        dst.append(128+x%128)
        x//=128
        if x>=128:
            dst.append(128+x%128)
            x//=128
    dst.append(x)


def columns(src,mode):
    # Reconstruct the underlying restricted-growth word and emit both spellings.
    a=array('I')
    last=array('I')
    plain=bytearray()
    compact=bytearray()
    for i,x in enumerate(read(src)):
        assert i<710000 and 0<=x<=2*i
        if x==0:
            label=len(last)
            last.append(i)
            plain.append(0)
            compact.append(0)
        else:
            assert i>0
            if mode:
                # Odd codes advance by (x+1)/2. Even codes move by 1-x/2.
                label=a[-1]+((x+1)//2 if x%2 else 1-x//2)
                assert 0<=label<len(last)
            else:
                assert x<=i
                label=a[i-x]
                assert last[label]==i-x
            put(plain,i-last[label])
            gap=label-a[-1]
            put(compact,2*gap-1 if gap>0 else 2-2*gap)
            last[label]=i
        a.append(label)
    assert src==(compact if mode else plain)
    return bytes(plain),bytes(compact),len(a),len(last)


def prefix(fields):
    raw=struct.pack('<11I',*map(len,fields))+b''.join(fields)
    return lzma.compress(raw,filters=[{'id':lzma.FILTER_LZMA2,'preset':6,'lc':2,'pb':0}])


def frame(packet,c):
    assert packet[0] in range(4)
    changed=bool(packet[0]&2)
    dec=lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    raw=dec.decompress(packet[1:])
    assert dec.eof
    fields=[]
    pos=44
    for length in struct.unpack_from('<11I',raw):
        fields.append(raw[pos:pos+length])
        pos+=length
    assert pos==len(raw)
    plain,compact,n,f=columns(fields[4],changed)
    fields[4]=plain
    old=prefix(fields)
    fields[4]=compact
    new=prefix(fields) if plain else old
    assert changed==(len(new)<len(old))
    assert packet[1:]==(new if changed else old)+dec.unused_data
    before=packet[:1] if not changed else bytes([packet[0]-2])
    c.update(frames=1,items=n,births=f,repeats=n-f,used=int(changed),
             tie=int(len(new)==len(old)),larger=int(len(new)>len(old)),
             prefix_before=len(old),prefix_after=min(len(new),len(old)),
             ref_before=len(plain),ref_candidate=len(compact),ref_after=len(compact if changed else plain))
    return before+old+dec.unused_data


def audit(key,root):
    content=(root/(key+'.d15k10u')).read_bytes()
    item=INDEX['U'][key]
    assert identity(content)==item['after']
    r=io.BytesIO(content)
    assert r.readline()==b'D15K10U\n'
    head=r.readline()+r.readline()
    assert head==(key+'\n'+str(ROWS[key]['scale'])+'\n').encode()
    writer=io.BytesIO(b'')
    writer.write(b'D15U8\n'+head)
    c=Counter()
    for _ in range(ROWS[key]['frames']):
        n=int(r.readline())
        assert n
        recovered=frame(r.read(abs(n)),c)
        writer.write(str(len(recovered) if n>0 else -len(recovered)).encode()+b'\n'+recovered)
    assert r.read(2)==b'0\n'
    writer.write(b'0\n'+r.read())
    assert identity(writer.getvalue())==item['before']==U8[key][:2]
    assert c['used']==item['changed']
    c.update(saved=len(writer.getvalue())-len(content))
    return c


def main():
    assert len(sys.argv)<=2
    root=Path(sys.argv[1]) if len(sys.argv)==2 else D/'ku'
    blind={k:[int(n),h] for k,n,h in (s.split() for s in (D/'referee.tsv').read_text().splitlines())}
    assert blind=={k:v['after'] for k,v in INDEX['J'].items()}
    assert set(ROWS)==set(U8)==set(blind)
    total=Counter()
    for key in sorted(ROWS):
        c=audit(key,root)
        print(key,'frames',c['frames'],'changed',c['used'],'references',c['items'],'repeats',c['repeats'],'saved',c['saved'],flush=True)
        total.update(c)
    print('TOTAL',dict(sorted(total.items())))
    assert total['frames']==37 and total['used']==22 and total['tie']==9 and total['larger']==6
    assert total['items']==12201179 and total['births']==2700302 and total['repeats']==9500877
    assert total['prefix_before']==12886352 and total['ref_before']==16889418 and total['saved']==2474450
    print('PASS seven restored U8 identities, nearest references, XZ choices and seven blind J digests')


if __name__=='__main__':main()
