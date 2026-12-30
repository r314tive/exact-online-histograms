"""Exact fixed binary tag lengths in the independent row model.

For each cut h, isolate a uniform field U in [0,2**h). The sum has the
form offset + U + 2**h * high. Count only the much smaller high part.
An optional second evaluation uses list-based sliding sums instead of
packed integer polynomials. No floating-point comparisons decide a bound.
"""
from pathlib import Path
from collections import Counter
import argparse,functools,hashlib,json,math,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import replay,pair
from shared import need,digest
def hints():
    depth=(HERE/'depths.json').read_bytes()
    need(digest(depth)=='7cf2cb199b8d2eb9d7adf095cf068bcf2f54c3600a3d6918906152aece3405e4','cut roster')
    return json.loads(depth)

def split(box,h):
    """For each field split a low part from a scaled high part."""
    anchor=None
    low=[]
    high=[]
    radius=0
    for j,(a,d) in enumerate(box):
        s=(a&-a).bit_length()-1
        need(h>=s,'small cut')
        u=min(h-s,d)
        low.append(u)
        if a==1 and u==h and anchor is None:anchor=j
        else:radius+=a*((1<<u)-1)
        if u<d:
            need(a*(1<<u)%(1<<h)==0,'high scaling')
            high.append((j,a>>(h-u),d-u))
    need(anchor is not None,'missing uniform field')
    need(sum(d for a,d in box)==sum(low)+sum(n for _,_,n in high),'accounting')
    return anchor,low,high,1+(radius>>h)


def packed(pieces,keep=False):
    """Multiply 1+z^m for each high bit, with disjoint integer slots."""
    n=sum(d for _,d in pieces)
    word=(n+8)//8
    stride=8*word
    z=1;end=0
    before=[]
    for a,d in pieces:
        if keep:before.append(z.to_bytes((end+1)*word,'little'))
        for bit in range(d):
            z+=z<<((a<<bit)*stride)
        end+=a*((1<<d)-1)
    raw=z.to_bytes((end+1)*word,'little')
    coeff=[int.from_bytes(raw[i:i+word],'little') for i in range(0,len(raw),word)]
    return coeff,before,word


def sliding(pieces):
    """Independent coefficient recurrence by subtracting an expired term."""
    prev=[1]
    for m,d in reversed(pieces):
        last=len(prev);period=m<<d
        cur=[0]*(last+period-m)
        for start in range(min(m,len(cur))):
            v=0
            for i in range(start,len(cur),m):
                if i<last:v+=prev[i]
                if i>=period:v-=prev[i-period]
                cur[i]=v
        prev=cur
    return prev


@functools.lru_cache(maxsize=16384)
def high_bounds(pieces,w,method):
    n=sum(d for _,d in pieces)
    p=sliding(pieces) if method=='sliding' else packed(pieces)[0]
    need(len(p)==1+sum(a*((1<<d)-1) for a,d in pieces),'support')
    need(min(p)>=0 and p==p[::-1] and sum(p)==1<<n,'mass and symmetry')
    maximum=max(p)
    start=(len(p)-w)//2
    low=min(p[start:start+w]) if start>=0 else 0
    return n,maximum,low


def certify(box,k,K,depth,method):
    h=k-depth
    need(h>0 and depth>0,'cut')
    _,_,high,w=split(box,h)
    pieces=tuple(sorted((m,d) for _,m,d in high))
    n,M,m=high_bounds(pieces,w,method)
    # A largest high fibre of M gives a tag with ceil(log2 M) high
    # bits. A window of w adjacent fibres, each of size >= m, gives
    # the converse. If its bound is poor use the variance converse.
    best=max(k,h+n-(M-1).bit_length())
    need(best<=K,'outside variance bound')
    if best<K:
        need(m>0 and m<<1>1<<(h+n-best),'window too small',k,K,depth,m,M)
    if best>k:need(M<=1<<(h+n-best),'invalid high bound')
    return best,h,n,w,M,m


def scan(k,raw,method,witness=None):
    it=iter(hints()[k])
    table=hashlib.sha256()
    def visit(R,unit,v,co,old,C,where):
        if old:return
        fields=[];values=[]
        for a,w in zip(co,v,strict=True):
            x,r=divmod(w,R)
            if x<2:continue
            base=1<<(x.bit_length()-1)
            need((2*base-1)*R+r<=unit,'clipped row')
            fields.append((a,x.bit_length()-1))
            values.append(x-base)
        need(fields and math.gcd(*(a for a,d in fields))==1,'weight scale')
        A=B=0
        V=1;total=0
        for a,d in fields:
            step=a&-a
            run=((1<<d)-1)*step
            if a==step:A|=run
            elif a==3*step:B|=run
            else:raise ValueError('unsupported weight')
            V+=a*a*((1<<(2*d))-1)
            total+=d
        fixed=pair.optimum(A,B)
        upper=(V.bit_length()-1)//2
        need(fixed<=upper,'empty interval')
        best=fixed
        if fixed<upper:
            depth=int(next(it),16)
            best,h,n,w,M,m=certify(fields,fixed,upper,depth,method)
            if best>fixed and witness is not None:witness(fields,values,h,best)
            if best==upper:C['variance_meets']+=1
            else:C['window_meets']+=1
            if (where[0],where[1],where[2])==('41000',0,11132):
                need(Counter(fields)==Counter({(1,31):64,(1,30):2}),'example')
                need((fixed,best,upper,h,n,w)==(31,33,34,25,394,65),'example bound')
                C['example']+=1
            evidence=(depth,n,w,M,m)
        else:
            C['mask_meets']+=1
            evidence=()
        C['gain'+str(best-fixed)]+=1
        C['saved']+=best
        C['b5']+=fixed
        C['bound']+=upper
        C['input']+=total
        C['cost']+=total-best
        C['rows']+=1
        line=[where[0],where[1],where[2],where[3].hex(),fields,fixed,upper,best,evidence]
        table.update((json.dumps(line,separators=(',',':'))+'\n').encode())
    counts=pair.census(k,raw,visit)
    need(next(it,None) is None,'unused depth')
    return counts,table.hexdigest()


def all_cases(method,path=None,data=None,witness=None):
    if path is None and data is None:
        if (HERE/'data').is_dir():data=HERE/'data'
        else:path=replay.FULL
    total=Counter()
    with replay.archive(path) as z:
        for k in replay.ORDER:
            if z:raw=z.read('codec/data/'+k+'.d15v3')
            else:raw=replay.C6.convert(replay.load_c6(data,k),k,False)[0]
            C,dg=scan(k,raw,method,witness)
            print(replay.line(k,'RATE',C),dg,flush=True)
            total.update(C)
    print(replay.line('TOTAL','RATE',total))
    need(total['saved']==13039916 and total['b5']==13021546 and total['bound']==13090520
         and total['cost']==375627773 and total['rows']==305661 and total['input']==388667689
         and total['gain1']==18192 and total['gain2']==89 and total['example']==1,
         'unexpected rate counts')
    print('PASS 305661 free rows, exact minimum 375627773 fixed tag bits')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group()
    source.add_argument('--zip',type=Path)
    source.add_argument('--data',type=Path)
    p.add_argument('--sliding',action='store_true',help='use independent moving sums')
    p.add_argument('--rank',action='store_true',help='encode and decode all improvements over B5')
    args=p.parse_args()
    action=None
    if args.rank:
        import ranks
        action=ranks.trial
    all_cases('sliding' if args.sliding else 'packed',args.zip,args.data,action)
