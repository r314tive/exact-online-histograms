"""Independent bounds on the frozen V3 witness rows.

Read the eleven columns *after* the unmodified V3 inverse. The selector
comes from the original XZ header. Neither of the new inverse routines is
used for this pass. The local law here is just one integer equation.
"""
from pathlib import Path
from collections import Counter
import functools,io,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import shared as L
from shared import dv,need
import layers


@functools.lru_cache(maxsize=16384)
def optimum(a,b):
    # DP for clear, small, full. Keep the best prefix satisfying the
    # digit-separation transitions. A nonzero terminal carry is fine.
    clear,small,full=0,-100000,-100000
    while a or b:
        x,y=a&1,b&1
        clear,small,full=(max(clear+int(bool(x|y)),small),full,
            max(max(small,full)+1 if y else -100000,
                clear+2 if x and y else -100000))
        a>>=1; b>>=1
    return max(clear,small,full)


@functools.lru_cache(maxsize=16384)
def separated(a,b):
    # Direct signed differences. A nontrivial prefix difference that is
    # zero modulo all processed places is a carry into the next place.
    current=set()
    while a or b:
        digits=(0,1,3,4) if (a&b&1) else ((0,1) if a&1 else ((0,3) if b&1 else (0,)))
        current={(c+x-y)//2 for x in digits for y in digits for c in current|{0}
                 if (c or x!=y) and (c+x-y)%2==0}
        if 0 in current:return False
        a//=2; b//=2
    return True


def row(R,unit,v,co,old,C,where=None):
    need(0<=old<=len(co) and min(co)>0,'bad selector or mass')
    # A shift by any other coordinate's multiplicity in either direction
    # keeps the field in its allowed interval. Check once per coordinate.
    m=max(co)
    widths=[]
    a=b=0
    for j,w in enumerate(v):
        q,r=divmod(w,R)
        if old==j+1:
            lo=int(r==0); hi=(unit-r)//R
        else:
            width=q.bit_length()-1
            if width<1:continue
            widths.append(width)
            lo=1<<width
            hi=min((lo<<1)-1,(unit-r)//R)
            if hi!=(lo<<1)-1:C['truncated']+=1
            if not old:
                factor=co[j]
                base=1
                while factor%2==0:
                    factor//=2; base*=2
                if factor==1:a|=base*(lo-1)
                elif factor==3:b|=base*(lo-1)
                else:raise ValueError('unrecognized odd factor')
        need(min(q-lo,hi-q)>=m,'insufficient margin',j)
    n=len(widths)
    C['low']+=sum(widths)
    C['variable']+=n
    C['interior']+=1
    C['pairs']+=n if old else n*(n-1)//2
    if old:
        C['prior']+=1
        return
    need(n>0,'empty row')
    C['rows']+=1
    C['whole']+=max(widths)
    C['single']+=(a|b).bit_count()
    if not b:C['powers_only']+=1
    if max(co)==1:C['ones_only']+=1
    best=optimum(a,b)
    # Match the DP against the actual selected erasure positions.
    x,y,ops=layers.plan([(w//R).bit_length() for w in v],co)
    need(not x&~a and not y&~b and x.bit_count()+y.bit_count()==best,'DP')
    u=t=0
    seen=set()
    for i,mask,odd,s in ops:
        need(i not in seen and 0<mask<1<<((v[i]//R).bit_length()-1),'field')
        need(co[i]==odd<<s and odd in (1,3),'weight')
        z=mask<<s
        if odd==1:
            need(not u&z,'duplicate unit')
            u|=z
        else:
            need(not t&z,'duplicate triple')
            t|=z
        seen.add(i)
    need((x,y)==(u,t),'wrong selection')
    need(separated(u,t),'actual mask is ambiguous')
    C['bits']+=best
    C['double']+=(u&t).bit_count()


def census(k,source,visit=row):
    c=bytes(map(int,k))
    counts=Counter()
    need([len(source),L.digest(source)]==L.PIN[k]['packed'],'V3 hash')
    f=io.BytesIO(source)
    case,R,_=dv.header(f,dv.V3)
    need(case==k and R==L.PIN[k]['scale'],'V3 header')
    unit=R*72072*10**12
    frame=-1
    while True:
        frame+=1
        n,blob=dv.read_frame(f)
        if not n:break
        if n<0:continue
        ctrl=dv.fields(dv.inflate(blob[1:],True)[0])[7]
        if ctrl:
            nr,pos=dv.one(ctrl,0)
            for _ in range(nr):_,pos=dv.one(ctrl,pos)
            sel=ctrl[pos:]
        else:sel=b''
        cols=dv.fields(dv.expand_frame(case,R,blob))
        if not sel:sel=bytes(cols[2].count(1))
        need(len(sel)==cols[2].count(1),'selector count')
        cur=iter(sel)
        num=0
        w=iter(a*R+b for a,b in zip(dv.words(cols[9]),dv.words(cols[10]),strict=True))
        ds=dv.ints(cols[4])
        for tag,g,h,mask,act in L.records(cols):
            if tag==1:
                co=L.coeff(c,g,h,mask)
                v=[next(w) for _ in co]
                visit(R,unit,v,co,next(cur),counts,(k,frame,num,g+h))
                num+=1
            elif tag!=2:
                for _ in range(1 if tag==0 else mask.bit_count()):
                    if not next(ds):next(w)
        need(all(next(it,None) is None for it in (cur,ds,w)),'leftover field')
    return counts
