"""Small changes must be rejected before the full ZIP is returned. No writes."""
from pathlib import Path
import sys,lzma
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
import k10 as K
from edge import reject
if not __debug__ or len(sys.argv)>2:raise SystemExit('Use python3 -IBS bad.py [ku]')


def change(src,i):
    b=bytearray(src)
    b[i]^=1
    return bytes(b)


def main(root):
    key='50000'
    a=K.stored(root,'U',key)
    b=K.one(a,'U',key,True)
    assert K.one(b,'U',key,False)==a
    for i in (0,7,len(a)//2,len(a)-1):
        reject(lambda:K.one(change(a,i),'U',key,True),'wrong input identity')
    for altered in (a[:-1],a+b'\0'):
        reject(lambda:K.one(altered,'U',key,True),'wrong input identity')
    reject(lambda:K.one(a,'U','41000',True),'wrong input identity')
    reject(lambda:K.one(a,'J',key,True),'wrong input identity')
    reject(lambda:K.one(a,'U',key,False),'wrong input identity')
    rest=K.read_checked(root/'other.bin',1263329,K.U.REST)
    reject(lambda:K.U.remainder(change(rest,0)),'archive remainder')
    reject(lambda:K.fresh(D/'bad.py'),'choose an unused name')
    reject(lambda:K.fresh(D),'choose an unused name')
    # Pretend a platform has returned different bytes even for a valid packet.
    actual=K.R.convert
    def incompatible(*args):
        data,n=actual(*args)
        return change(data,len(data)-1),n
    try:
        K.R.convert=incompatible
        reject(lambda:K.one(a,'U',key,True),'wrong output identity')
    finally:
        K.R.convert=actual
    # Produce valid, different XZ data for the exact same bytes on real frames.
    key='32000'
    a=K.stored(root,'U',key)
    current=K.R.xz
    changed=0
    def other(src):
        nonlocal changed
        packed=lzma.compress(src,filters=[dict(id=lzma.FILTER_LZMA2,preset=6,lc=2,pb=0,dict_size=1<<24)])
        assert lzma.decompress(packed)==src and packed!=current(src)
        changed+=1
        return packed
    try:
        K.R.xz=other
        reject(lambda:K.one(a,'U',key,True),'wrong output identity')
        assert changed==5
    finally:
        K.R.xz=current
    print('PASS 14 negative checks including alternative valid XZ for five modified frames')


if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else D/'ku')
