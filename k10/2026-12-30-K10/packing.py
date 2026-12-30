"""Independent finite checks of the hypotheses of Spread and Ordinal."""
from pathlib import Path
from collections import Counter,defaultdict
import math,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import shared as L
from shared import need
import pair,layers,conditional


def weigh(R,unit,v,co,old,C,where):
    pair.row(R,unit,v,co,old,C,where)
    if old:return
    q=[w//R for w in v]
    box=[(int(m),x.bit_length()-1) for m,x in zip(co,q) if x>1]
    need(all(((1<<x.bit_length())-1)*R+w%R<=unit for x,w in zip(q,v) if x>1),'clipped row')
    g=math.gcd(*(m for m,w in box))
    box=[(m//g,w) for m,w in box]
    occupied=sum(w for m,w in box)
    span=1+sum(m*((1<<w)-1) for m,w in box)
    V=1+sum(m*m*((1<<(2*w))-1) for m,w in box)
    lens=[x.bit_length() for x in q]
    a,b,_=layers.plan(lens,co)
    k=a.bit_count()+b.bit_count()
    vbound=(V.bit_length()-1)//2
    sbound=span.bit_length()-1
    need(k<=vbound<=sbound,'bounds')
    C['offered']+=occupied
    C['var']+=vbound
    C['span']+=sbound
    C['extra'+str(vbound-k)]+=1
    C['free'+str(sbound-k)]+=1
    if g!=1:C['scaled']+=1
    i,j=conditional.pick(lens,co)
    X=1<<(lens[i]-1)
    Y=1 if j is None else 1<<(lens[j]-1)
    x=q[i]-X
    y=0 if j is None else q[j]-Y
    a=co[i]
    b=1 if j is None else co[j]
    g=math.gcd(a,b)
    u,t=a//g,b//g
    # Certify the integer hypotheses in HistogramOrdinal.Band.
    r=0 if t==1 else pow(u,-1,t)
    s=(1-r*u)//t
    need(r*u+s*t==1 and min(u,t)>0,'unit')
    left=min(x//t,(Y-1-y)//u)
    right=min((X-1-x)//t,y//u)
    x0,y0=x-t*left,y+u*left
    n=left+right+1
    need((x0,t,n)==conditional.interval(a,b,X,Y,a*x+b*y),'fibre')
    need(0<=x0 and y0<Y and n>0 and x0+t*(n-1)<X and 0<=y0-u*(n-1),'inside')
    need((x0<t or Y<=y0+u) and (X<=x0+t*n or y0<u*n),'extreme points')
    need(u*x+t*y==u*x0+t*y0 and s*(x-x0)+r*(y0-y)==left,'ordinal')
    limit=1+min((X-1)//t,(Y-1)//u)
    width=X.bit_length()+Y.bit_length()-2
    need(n<=limit and width-(limit-1).bit_length()==k,'pair uniform')
    C['raw']+=width
    C['individual']+=(n-1).bit_length()
    C['improved']+=int((n-1).bit_length()<(limit-1).bit_length())
    if j is None:C['dummy']+=1
    if len(box)==2:C['two']+=1
    case,frame,num,key=where
    if (case,frame,num)==('41000',0,15218):
        need(key.hex()=='0500000000000500' and co==bytes([1,1]),'counterexample key')
        need((i,j)==(0,1) and q==[1067424283292,916635571749] and all(w%R==0 for w in v),'example')
        need(n==214963400510 and k==39 and width-(n-1).bit_length()==40,'conditional gain')
        need((X+x0,X+x0+n-1)==(884548227266,1099511627775),'example ends')
        C['example']+=1
    return n


def inspect(case,source):
    lengths=defaultdict(list)
    def visit(R,unit,v,co,old,C,where):
        n=weigh(R,unit,v,co,old,C,where)
        if n is not None:lengths[len(where[3])].append(n)
    out=pair.census(case,source,visit)
    all_n=[n for l in sorted(lengths) for n in lengths[l]]
    need(len(all_n)==out['rows'] and not out['truncated'],'independent rows')
    for start in range(0,len(all_n),256):
        block=all_n[start:start+256]
        size=(math.prod(block)-1).bit_length()
        out['groups']+=1
        out['ordinal']+=size
        out['suffix']+=(size+7)//8
    return out


if __name__=='__main__':
    import replay
    total=Counter()
    with replay.archive(Path(sys.argv[1]) if len(sys.argv)>1 else replay.FULL) as z:
        for k in replay.ORDER:
            C=inspect(k,z.read('codec/data/'+k+'.d15v3'))
            print(replay.line(k,'PACK',C),flush=True)
            total.update(C)
    print(replay.line('TOTAL','PACK',total))
