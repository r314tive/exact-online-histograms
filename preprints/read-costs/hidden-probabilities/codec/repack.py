"""Re-encode a reference JSON array. The canonical JSON stream is fixed.
Different XZ libraries may produce different compressed bytes.
"""
from pathlib import Path
from io import BytesIO
import gzip,hashlib,sys,os
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here),str(here.parent/'tools')]
import mixed as m
import unmix as u
import pack
import d15v3

def verify(src,case):
    stats={}
    ref=m.META[m.NAMES[case]]
    digest=hashlib.sha256()
    size=0
    for block in u.decode(src,case,stats):
        size+=len(block)
        digest.update(block)
    stats['raw']=[size,digest.hexdigest()]
    for k in ('raw','records','derived'):
        m.need(stats[k]==ref[k],'output changed '+k)

def repack(src,dest,case):
    ref=m.META[m.NAMES[case]]
    # pack.repack checks even the original weights omitted by the residual rule.
    # The intermediate uses bounded space and never appears in the destination.
    with BytesIO() as intermediate:
        pack.repack(src,intermediate,case,ref)
        intermediate.seek(0)
        data=intermediate.getvalue()
    with BytesIO() as q2:
        m.encode(case,q2,data)
        del data
        q2.seek(0)
        d15v3.transcode(q2,dest,verify_xz=False)

def create(case,src,path):
    with path.open('xb') as dest:
        try:
            repack(src,dest,case)
            dest.flush()
            with path.open('rb') as f:verify(f,case)
        except BaseException:
            path.unlink()
            raise
    print('PASS canonical bytes and counts',case,path.stat().st_size)

if __name__=='__main__':
    if len(sys.argv)!=4 or sys.argv[1] not in m.NAMES:
        raise SystemExit('usage: repack.py CASE SOURCE.json[.gz] TARGET.d15v3')
    case,source,dest=sys.argv[1:]
    with (gzip.open(source,'rb') if source.endswith('.gz') else open(source,'rb')) as f:
        create(case,f,Path(dest))
