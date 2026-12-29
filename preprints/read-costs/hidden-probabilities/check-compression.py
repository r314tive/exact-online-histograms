"""Restore and re-encode every witness one frame at a time, checking the two column streams."""
from collections import Counter
from pathlib import Path
from io import BytesIO
import json
import subprocess
import sys
import hashlib

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'codec'))
import d15v3 as codec

def one(c,ref):
    sums=Counter()
    def observe(frame):
        assert frame['column_equal'] and frame['event']=='frame' and frame['case']==c
        sums.update(frame['details'])
        sums['affected']+=int(frame['details']['omitted']>0)
    path=root/'codec/data'/(c+'.d15v3')
    with path.open('rb') as f, BytesIO() as q:
        assert [path.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest()]==ref['packed']
        f.seek(0)
        back=codec.transcode(f,q,restore=True)
        assert back['source']==ref['packed']
        q.seek(0)
        out=codec.transcode(q,emit=observe)
        assert out['source']==back['output']
        assert out['frames']==back['frames']==ref['frames']
        assert out['framed_raw_sha256']==back['framed_raw_sha256']==ref['framed_raw_sha256']
        print('PASS columns',c,'reference Q2 bytes',back['output']==ref['q2'],
              'reference V3 bytes',out['output']==ref['packed'],flush=True)
        sums.update(dict(frames=out['frames'],columns=out['raw_bytes']))
        return sums

def main():
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('usage: python3 -IBS check-compression.py')
    subprocess.run([sys.executable,'-IBS','check-files.py'],cwd=root,check=True)
    refs=json.loads((root/'codec/transport.json').read_text(encoding='ascii'))
    assert len(refs)==7
    counts=Counter()
    for c,ref in sorted(refs.items()):counts.update(one(c,ref))
    print(dict(counts))
    assert tuple(counts[k] for k in ('frames','columns','fresh','omitted','FIVE','affected'))==(
        37,284321116,13604571,192571,155780,26)
    print('PASS all column digests and recovered slot counts. Compressed byte identity is reported separately.')

if __name__=='__main__':main()
