"""Read the discovery output. Validate the inventory, never mathematical sufficiency."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
tools=runpy.run_path(str(here/'points.py'))
expected=dict(F=24101,H=470,L=161701,P=52958,R=727,U=2168,X=74388)
width=dict(F=1,H=2,L=6,P=4,R=0,U=3,X=6)
digest='aaa79c4dc6475f1089df7aee8d2f7ed3e7666a6caa734cc04e36aeb063259deb'

def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mask',type=int,help='show one representative and its parameters')
    p.add_argument('--pending',action='store_true',help='write the 2,168 pending rows to stdout')
    args=p.parse_args()
    source=here/'screen.txt.gz'
    h=sha256()
    counts,groups=Counter(),Counter()
    previous=1<<35
    hit=None
    with gzip.open(source,'rb')as stream:
        for raw in stream:
            h.update(raw)
            prefix,mask,tag,*params=raw.decode('ascii').split()
            mask=int(mask)
            assert prefix=='w' and 0<mask<previous and mask.bit_count()==10
            previous=mask
            assert len(params)==width[tag]
            a=tuple(map(int,params))
            if tag in 'PL':
                assert all(0<u<1024 for u in a)
                assert all((u|v)==1023 for u,v in zip(a[::2],a[1::2]))
            if tag=='F':assert a[0].bit_count()>=8 and 0<a[0]<1024
            if tag=='H':assert 0<a[0]<1024 and a[0].bit_count()==7 and a[1].bit_count()==1 and a[0]&a[1]
            if tag=='X':assert 1<=a[0]<=3 and sum(a[1:])==3*a[0] and min(a[1:])>=-a[0]
            if tag=='U':
                groups[a[0]]+=1
                if args.pending:print(raw.decode('ascii').rstrip())
            if mask==args.mask:hit=(mask,tag,*a)
            counts[tag]+=1
    assert h.hexdigest()==digest
    assert counts==expected and groups=={6:902,7:1266}
    if args.mask is not None:
        if hit is None:raise SystemExit('No such representative.')
        print(*hit);print(tools['describe'](args.mask))
    if not args.pending:
        print('PASS data inventory',sum(counts.values()),dict(sorted(counts.items())))
        print('Pending: at most six on a hyperplane',groups[6],', exactly seven',groups[7])
        print('No geometric certificate was verified by this reader.')

if __name__=='__main__':main()
