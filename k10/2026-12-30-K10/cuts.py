"""Choose a certified cut from a row shape, without a hint file or a sum."""
from pathlib import Path
import functools,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import rates,layers
from shared import need

@functools.lru_cache(maxsize=16384)
def find(box,k,K):
    """box is sorted, k bits can be erased, K is the variance ceiling."""
    anchor=max(d for a,d in box if a==1)
    lower=max(layers.shift(a) for a,d in box)
    for depth in (2,4,6,8,9,10,11,12,13):
        h=k-depth
        if not max(1,lower)<=h<=anchor:continue
        _,_,high,w=rates.split(box,h)
        pieces=tuple(sorted((a,d) for _,a,d in high))
        area=1+sum(a*((1<<d)-1) for a,d in pieces)
        n=sum(d for a,d in pieces)
        # Prefer moving sums for large dense products.
        method='sliding' if area*(n+1)>20_000_000 else 'packed'
        n,M,m=rates.high_bounds(pieces,w,method)
        best=max(k,h+n-(M-1).bit_length())
        need(best<=K,'variance ceiling')
        if best==K or (m>0 and h+n>=best and 2*m>1<<(h+n-best)):
            return best,depth
    raise ValueError(('no cut',box,k,K))

def formula(box,k):
    V=1+sum(a*a*((1<<(2*d))-1) for a,d in box)
    K=(V.bit_length()-1)//2
    need(k<=K,'mask vs variance')
    return (k,0) if k==K else find(tuple(sorted(box)),k,K)

