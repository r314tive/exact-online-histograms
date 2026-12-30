"""Frame-local D15V3. Python 3.11+ standard library only.

The upper bits are represented by bit lengths, followed by a dense little-endian
bitstream of all mantissas. Zero and one have no mantissa.

A transport for the eleven D15Q2 columns. This is not a policy checker.
Use compact_frame/expand_frame for one frame or transcode for whole files.
Inputs are bounded research artifacts. Authenticate untrusted files separately.
"""
from array import array
from collections import Counter
import hashlib
import io
import itertools
import json
import lzma
import math
import struct
import sys

Q2=b'D15Q2\n'
V3=b'D15V3\n'
XZ=b'\xfd7zXZ\x00'
HEADER=struct.Struct('<11I')
MAXRAW=64<<20
MAXBODY=100_000_000
MAXSLOTS=710000
MAXGROUPS=400000
SPLIT=frozenset(('11111','21110','22100'))
BLOCK={'50000':7,'41000':6,'32000':5,'31100':5}
CASES=tuple(sorted(SPLIT|set(BLOCK)))
D=range(5)
SKIP=5

def require(test,why):
    if not test:raise ValueError(why)

def histograms(k):
    return sorted(bytes(t.count(i) for i in D)
                  for t in itertools.combinations_with_replacement(D,k))
ANSWER=histograms(5)
ORD={y:i for i,y in enumerate(ANSWER)}
SQUARE=[z for z in histograms(4) if max(z)>1]
require(len(ANSWER)==126 and len(SQUARE)==65,'histogram order')

def fields(raw):
    require(HEADER.size<=len(raw)<=MAXRAW,'unpacked frame size')
    sizes=HEADER.unpack_from(raw)
    p=HEADER.size
    require(p+sum(sizes)==len(raw),'column lengths')
    cols=[]
    for n in sizes:
        cols.append(raw[p:p+n])
        p+=n
    return cols

def assemble(cols):
    require(len(cols)==11 and sum(map(len,cols))+HEADER.size<=MAXRAW,'assembled frame size')
    return HEADER.pack(*map(len,cols))+b''.join(cols)

def planes(raw,width=8):
    require(len(raw)%width==0,'bad row width')
    return b''.join(raw[i::width] for i in range(width))

def unplanes(raw,width=8):
    n,r=divmod(len(raw),width)
    require(not r,'bad plane count')
    a=bytearray(len(raw))
    for j in range(width):a[j::width]=raw[j*n:(j+1)*n]
    return a

def words(raw):
    values=array('Q',unplanes(raw))
    require(values.itemsize==8,'word width')
    if sys.byteorder=='big':values.byteswap()
    return values

def wplanes(xs):
    a=array('Q',xs)
    if sys.byteorder=='big':a.byteswap()
    return planes(a.tobytes())

def mask_iter(raw,width):
    n,r=divmod(len(raw),width)
    require(not r,'mask length')
    for j in range(n):yield int.from_bytes(raw[j::n],'little')

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def put(buf,x):
    require(0<=x<1<<64,'integer range')
    while x>127:
        buf.append((x&127)|128)
        x>>=7
    buf.append(x)

def one(data,i):
    v=0
    for shift in range(0,64,7):
        require(i<len(data),'truncated integer')
        b=data[i]
        i+=1
        v|=(b&127)<<shift
        if b<128:
            require((not shift or b) and v<1<<64,'overlong integer')
            return v,i
    raise ValueError('integer overflow')

def ints(data):
    i=0
    while i<len(data):
        x,i=one(data,i)
        yield x

def residues(rs,R):
    gaps,dens,nums=bytearray(),bytearray(),bytearray()
    last=-1
    for i,r in enumerate(rs):
        if not r:continue
        d=math.gcd(r,R)
        put(gaps,i-last-1)
        put(dens,R//d)
        put(nums,r//d)
        last=i
    return struct.pack('<II',len(gaps),len(dens))+gaps+dens+nums

def restore_residues(data,count,R):
    require(len(data)>=8,'short residues')
    ng,nd=struct.unpack_from('<II',data)
    a=8+ng
    b=a+nd
    require(b<=len(data),'residue lengths')
    out=array('Q',[0])*count
    i=-1
    for gap,d,p in zip(ints(data[8:a]),ints(data[a:b]),ints(data[b:]),strict=True):
        i+=gap+1
        require(i<count and 0<p<d and R%d==0 and math.gcd(p,d)==1,'invalid residual fraction')
        out[i]=p*(R//d)
    return out

def symbol(a):
    require(-1<=a<5,'action')
    return 5 if a==-1 else a

def action(a):
    require(0<=a<=5,'stored action')
    return -1 if a==5 else a

def parse(k):
    return json.loads(k[1:]+b']')

def literal(item):
    return b'['+json.dumps(item,separators=(',',':')).encode('ascii')[:-1]+b'\n'

def split_order(h):
    require(len(h)==6,'R history')
    acts=(5,) if h[-1]==5 else (h[-1],5)
    ranges=[range(h[:-1].count(i)+1) for i in D]
    return [(bytes(g),a) for g in itertools.product(*ranges) for a in acts]

def pack_lit(case,lit):
    if not lit:return b''
    if case in BLOCK:
        rows=bytearray()
        for k in lit.splitlines():
            kind,t,g,*tail=parse(k)
            require(kind in ('b','T','o') and 0<=t<8 and len(g)==5,'block literal')
            a=z=0
            if kind!='b':
                act,y=tail
                a=symbol(act)
                if kind=='o':z=ORD[bytes(y)]
                else:
                    tmp=g.copy()
                    if a!=5:tmp[a]+=1
                    diff=[i for i in D if tmp[i]!=y[i]]
                    z=diff[0] if diff else 5
            rows.extend(['bTo'.index(kind)*8+t,*g,a,z])
        return planes(rows,8)
    kinds,hs,pm,rm,bs=(bytearray() for _ in range(5))
    def items():
        for k in lit.splitlines():
            kind,h,*rest=parse(k)
            if kind=='b':yield ('b',bytes(h)),symbol(rest[0])
            else:yield (kind,bytes(map(symbol,h))),rest
    for (kind,h),items_run in itertools.groupby(items(),key=lambda z:z[0]):
        if kind=='b':
            for _,a in items_run:
                require(len(h)==5,'b histogram')
                kinds.append(98)
                bs.extend(h)
                bs.append(a)
            continue
        require(kind in ('P','R') and 1<=len(h)<=6,'literal run')
        kinds.append(ord(kind))
        hs.append(len(h))
        hs.extend(h)
        mask=0
        if kind=='R':order={item:i for i,item in enumerate(split_order(h))}
        for _,fields_run in items_run:
            if kind=='P':j=ORD[bytes(fields_run[0])]
            else:j=order[bytes(fields_run[0]),symbol(fields_run[1])]
            mask|=1<<j
        if kind=='P':pm.extend(mask.to_bytes(16,'little'))
        else:rm.extend(mask.to_bytes(8,'little'))
    return (struct.pack('<4I',len(kinds),len(hs),len(pm),len(rm))+
            kinds+hs+planes(pm,16)+planes(rm,8)+bs)

def restore_lit(case,data,count):
    require(0<count<=MAXGROUPS and data,'literal count')
    out=bytearray()
    n=0
    def add(item):
        nonlocal n
        n+=1
        require(n<=count and len(out)<MAXRAW,'literal overflow')
        out.extend(literal(item))
    if case in BLOCK:
        require(len(data)==8*count,'block length')
        for s in struct.iter_unpack('<8B',unplanes(data)):
            kind,t=divmod(s[0],8)
            require(kind<3,'literal tag')
            g=list(s[1:6])
            a,z=s[6:8]
            item=['bTo'[kind],t,g]
            if kind==1:
                require(z<=5,'T decrement')
                y=g.copy()
                if a<5:y[a]+=1
                if z!=5:y[z]-=1
                item.extend([action(a),y])
            elif kind==2:
                require(z<126,'answer ordinal')
                item.extend([action(a),list(ANSWER[z])])
            else:require(a==z==0,'b padding')
            add(item)
    else:
        require(len(data)>=16,'split header')
        nk,nh,np,nr=struct.unpack_from('<4I',data)
        k=16+nk
        h=k+nh
        p=h+np
        r=p+nr
        require(nk<=count and r<=len(data),'split lengths')
        hs=iter(data[k:h])
        pm=mask_iter(data[h:p],16)
        rm=mask_iter(data[p:r],8)
        bs=iter(data[r:])
        for tag in data[16:k]:
            if tag==98:
                g=[next(bs) for _ in D]
                add(['b',g,action(next(bs))])
                continue
            require(tag in (80,82),'split kind')
            length=next(hs)
            require(1<=length<=6,'history length')
            history=bytes([next(hs) for _ in range(length)])
            v=list(map(action,history))
            if tag==80:
                mask=next(pm)
                require(0<mask<1<<126,'P mask')
                for i in bits(mask):add(['P',v,list(ANSWER[i])])
            else:
                order=split_order(history)
                mask=next(rm)
                require(0<mask<1<<len(order),'R mask')
                for i in bits(mask):
                    g,a=order[i]
                    add(['R',v,list(g),action(a)])
        require(all(next(it,None) is None for it in (hs,pm,rm,bs)),'unused literal data')
    require(n==count and len(out)<=MAXRAW,'reconstructed literal count')
    return bytes(out)

def blocks(c,g,h):
    d={}
    for i in D:
        if i not in h:d.setdefault((c[i],g[i]),[]).append(i)
    return [t for t in d.values() if len(t)>1]

def mult(y,b):
    # Number of distinct answers under the point stabilizer of the action.
    a=1
    for block in b:
        vals=Counter(y[i] for i in block)
        a*=math.factorial(len(block))//math.prod(math.factorial(k) for k in vals.values())
    return a

def canonical(c,g,h):
    # Sort retained counts within labels, breaking ties by first letter position.
    order=sorted(D,key=lambda i:(-c[i],g[i],h.index(i) if i in h else len(h)))
    return bytes(g[i] for i in order)+bytes(order.index(i) if i!=5 else 5 for i in h)

def subwords(h):
    for w in itertools.product(*[(x,5) for x in h]):yield bytes(w)

def subcounts(g):
    for b in itertools.product(*[range(n+1) for n in g]):
        yield bytes(b),math.prod(math.comb(x,y) for x,y in zip(g,b))

def full_skip(c,g,h,unit):
    z=[c[i]+g[i]+h.count(i) for i in D]
    d,r=divmod(unit,math.comb(sum(z)+1,5))
    require(not r,'nonintegral full mass')
    return d*(math.comb(sum(z),5)+math.prod(sorted(z)[:4]))

def plus(row,i,k=1):
    row[i]=row.get(i,0)+k

class Structure:
    """Resolve all distances against fresh slot addresses before forming equations."""
    def __init__(self,case,R,cols):
        lit,gp,tags,arcs,dist,cp,cf,_,ct=cols[:9]
        self.c=c=bytes(map(int,case))
        self.unit=R*72072*10**12
        self.R=R
        self.split=case in SPLIT
        self.b=BLOCK.get(case,5)
        self.answers={}
        self.moves={}
        self.incoming={}
        self.parts={}
        self.read={}
        self.short={}
        self.fresh=0
        require(0<len(tags)<=MAXGROUPS and tags.count(4)==len(arcs) and
                tags.count(0)==lit.count(b'\n'),'tag count')
        history=array('I')
        off=ints(dist)
        def pop():
            d=next(off)
            require(d<=len(history),'backward distance')
            i=history[-d] if d else self.fresh
            self.fresh+=int(not d)
            history.append(i)
            return i
        p,f,t=mask_iter(cp,16),mask_iter(cf,16),mask_iter(ct,12)
        ac=iter(arcs)
        li=iter(lit.splitlines())
        saved={}
        where=0
        for tag in tags:
            if tag==0:
                self.use_literal(next(li),pop())
                continue
            require(where+6<=len(gp),'short context')
            g=gp[where:where+5]
            length=gp[where+5]
            h=gp[where+6:where+6+length]
            where+=6+length
            require(length==len(h)<=4 and sum(g)<=7 and max(h,default=0)<=5,'bad context')
            key=g+h
            if tag==1:
                mask=next(p)
                require(0<mask<1<<126 and key not in self.parts,'partial mask or duplicate')
                if ct:
                    b=blocks(c,g,h)
                    coeff=bytes(mult(ANSWER[i],b) for i in bits(mask))
                    self.parts[key]=self.fresh,coeff
                self.fresh+=mask.bit_count()
            elif tag==2:
                require(0<next(f)<1<<126,'forced mask')
            else:
                require(tag==4,'unexpected tag')
                mask,act=next(t),next(ac)
                seed=mask&((1<<65)-1)
                require(mask<1<<90 and act<64 and not (act&32 and seed),'orbit mask')
                if cp:
                    if seed:
                        b=blocks(c,g,h)
                        stored={}
                        for j in bits(seed):plus(stored,pop(),mult(SQUARE[j],b))
                        saved[key]=stored
                    if act&1 and key in saved:
                        row=self.read.setdefault(key,{})
                        for i,k in saved[key].items():plus(row,i,k)
                else:
                    for _ in range(seed.bit_count()):pop()
                if mask>>65:
                    actions=self.short.setdefault(key,{})
                    for j in bits(mask>>65):
                        a,missing=divmod(j,5)
                        k=1 if missing==a or missing in h else sum(
                            i not in h and i!=a and c[i]==c[missing] and g[i]==g[missing] for i in D)
                        i=pop()
                        plus(actions.setdefault(a,{}),i,k)
                        if cp and a==0:plus(self.read.setdefault(key,{}),i,k)
            require(self.fresh<=MAXSLOTS,'slot count')
        require(where==len(gp) and all(next(it,None) is None for it in (ac,li,off,p,f,t)),'unconsumed structural data')
        require(self.fresh<=MAXSLOTS,'too many slots')

    def use_literal(self,k,index):
        kind,*rest=parse(k)
        if self.split:
            if kind=='b':
                g,a=rest
                self.incoming[bytes(g)+bytes([symbol(a)])]=index
            elif kind=='P':
                hist,y=rest
                h=bytes(map(symbol,hist))
                b=blocks(self.c,bytes(5),h)
                plus(self.answers.setdefault(h,{}),index,mult(y,b))
            else:
                require(kind=='R','unexpected split key')
                hist,g,a=rest
                h=bytes(map(symbol,hist))
                plus(self.moves.setdefault(h,{}),index)
        else:
            t,gg,*tail=rest
            g=bytes(gg)
            if kind=='b':
                self.incoming[t,g]=index
            else:
                require(kind in ('o','T'),'unexpected block key')
                act,y=tail
                a=symbol(act)
                b=blocks(self.c,g,bytes([a]))
                d=self.answers if kind=='o' else self.moves
                plus(d.setdefault((t,g,a),{}),index,mult(y,b))

    def equations(self):
        # A nonzero FIVE row chooses its largest fresh address, once per frame.
        # Sorting by this address ensures only smaller dependencies are needed.
        table={}
        for actions in self.short.values():
            anchor=actions[min(actions)]
            for a in sorted(actions)[1:]:
                eq=Counter(actions[a])
                eq.subtract(anchor)
                eq={i:k for i,k in eq.items() if k}
                if eq:
                    i=max(eq)
                    if i not in table:table[i]=eq
        used=set()
        for i in sorted(table):
            row=table[i]
            used.update(row)
            yield 'FIVE',i,row,0
        del table
        for name,target,others,total in self.literal_sums():
            row=Counter(target)
            for sign,rhs in others:
                if sign==1:row.update(rhs)
                else:row.subtract(rhs)
            row={i:k for i,k in row.items() if k}
            i=next((k for k in reversed(target) if k not in used and row.get(k,0)),None)
            if i is not None:
                used.update(row)
                yield name,i,row,total

    def literal_sums(self):
        ans,mov=self.answers,self.moves
        if self.split:
            anchors={}
            for h in sorted(ans,key=len):
                h0=h[:-1]
                if h[-1]==5 and 5 not in h0:
                    g=bytes(5)
                    terms=[]
                    for w in subwords(h0):
                        if w!=h0:
                            k=canonical(self.c,g,w+b'\x05')[5:]
                            if k in ans:terms.append((1,ans[k]))
                    yield 'Pfull',ans[h],terms,full_skip(self.c,g,h0,self.unit)
                elif h[-1]!=5:
                    if h0 in anchors:yield 'Pread',ans[h],[(-1,anchors[h0])],0
                    else:anchors[h0]=ans[h]
            anchors={}
            for h,row in mov.items():
                if h[-1]==5:
                    if h in ans:yield 'Rskip',row,[(-1,ans[h])],0
                elif h[:-1] in anchors:
                    yield 'Rread',row,[(-1,anchors[h[:-1]])],0
                else:anchors[h[:-1]]=row
        else:
            for (t,g,a),row in ans.items():
                if a!=5 and (t,g) in self.incoming:
                    yield 'o',row,[(1,ans.get((t,g,5),{})),(-1,{self.incoming[t,g]:1})],0
            for key,row in mov.items():
                if key in ans:yield 'T',row,[(-1,ans[key])],0

    def partmass(self,v,choices=None):
        """Generate X indices when writing, or fill omitted X values when reading."""
        if not self.parts or not self.read:
            require(not choices,'extra X choices')
            return b'',Counter()
        write=choices is None
        if write:choices=bytearray(len(self.parts))
        require(len(choices)==len(self.parts),'X choices')
        stats=Counter()
        reads={k:sum(v[j]*d for j,d in row.items()) for k,row in self.read.items()}
        totals={}
        # Strictly shorter contexts have already been reconstructed.
        order=sorted(enumerate(self.parts),key=lambda p:len(p[1]))
        for pos,key in order:
            start,coeff=self.parts[key]
            if write or not choices[pos]:
                total=sum(v[start+i]*d for i,d in enumerate(coeff))
            if key not in reads or (not write and not choices[pos]):
                require(not choices[pos],'unavailable X read')
                totals[key]=total
                continue
            incoming,name=self.entry(v,key,reads,totals)
            if incoming is None or (write and incoming!=total+reads[key]):
                require(write,'X dependency missing')
                totals[key]=total
                stats['X_unavailable' if incoming is None else 'X_unmatched']+=1
                continue
            if write:
                j=max(range(len(coeff)),key=lambda i:(bool(v[start+i]%self.R),v[start+i]))
                choices[pos]=j+1
            else:
                j=choices[pos]-1
                require(0<=j<len(coeff) and v[start+j] is None,'invalid X target')
                total=incoming-reads[key]
                remaining=total-sum(v[start+i]*d for i,d in enumerate(coeff) if i!=j)
                w,r=divmod(remaining,coeff[j])
                require(not r and 0<w<=self.unit,'X divisibility or range')
                v[start+j]=w
            totals[key]=total
            stats[name]+=1
        return bytes(choices),stats

    def entry(self,v,key,reads,totals):
        g,h=key[:5],key[5:]
        if len(h)==int(self.split):
            idx=self.incoming.get(key if self.split else (self.b,g))
            return (None if idx is None else v[idx]),'Xb'
        if not h:return None,'Xempty'
        if h[-1]!=5:return reads.get(key[:-1]),'Xread'
        if sum(g)<self.b or 5 in h[:-1]:return totals.get(key[:-1]),'Xskip'
        t=full_skip(self.c,g,h[:-1],self.unit)
        for b,n in subcounts(g):
            for w in subwords(h[:-1]):
                if b==g and w==h[:-1]:continue
                k=canonical(self.c,b,w)
                if k not in totals:return None,'Xforced'
                t-=n*totals[k]
        return t,'Xforced'

def control_bytes(reject,choices):
    if not any(choices):choices=b''
    if not reject and not choices:return b''
    b=bytearray()
    put(b,len(reject))
    prev=-1
    for j in reject:
        put(b,j-prev-1)
        prev=j
    return bytes(b)+choices

def controls(data,nrules,s):
    bad=set()
    pos=0
    if data:
        n,pos=one(data,pos)
        require(n<=nrules,'rejection count')
        prev=-1
        for _ in range(n):
            gap,pos=one(data,pos)
            prev+=gap+1
            require(prev<nrules,'rejection index')
            bad.add(prev)
    expected=len(s.parts) if s.read else 0
    x=data[pos:]
    require((not x and (bad or not data)) or (len(x)==expected and any(x)),'selector length')
    return bad,x if x else bytes(expected)

def mantissas(vals):
    low=bytearray()
    b=bytearray()
    x=0
    used=0
    for v in vals:
        n=v.bit_length()
        b.append(n)
        if n>1:
            w=n-1
            x|=(v^(1<<w))<<used
            used+=w
            if used>=8:
                s=used//8
                low.extend((x&((1<<(8*s))-1)).to_bytes(s,'little'))
                used-=s*8
                x>>=s*8
    if used:low.append(x)
    return bytes(b),bytes(low)

def unpack(b,low):
    used=x=pos=0
    for n in b:
        require(n<=64,'quotient exponent')
        if n<=1:
            yield n
            continue
        w=n-1
        if w>used:
            s=(w-used+7)//8
            require(pos+s<=len(low),'truncated mantissas')
            x|=int.from_bytes(low[pos:pos+s],'little')<<used
            pos+=s
            used+=8*s
        yield (1<<w)|(x&((1<<w)-1))
        x>>=w
        used-=w
    require(x==0 and pos==len(low) and used<8,'mantissa padding and length')

def compact_frame(case,R,raw):
    """Make exactly one candidate. All decisions use this frame and the outer header."""
    cols=fields(raw)
    require(not cols[7] and 0<len(cols[9])==len(cols[10])<=8*MAXSLOTS,'Q2 numeric columns')
    s=Structure(case,R,cols)
    v=[]
    for a,r in zip(words(cols[9]),words(cols[10]),strict=True):
        w=a*R+r
        require(r<R and 0<w<=s.unit,'source mass')
        v.append(w)
    require(len(v)==s.fresh,'source slot count')
    stats=Counter(fresh=len(v))
    removed=set()
    reject=[]
    for j,(name,i,row,total) in enumerate(s.equations()):
        if sum(v[k]*d for k,d in row.items())!=total:
            reject.append(j)
            stats[name+'_unmatched']+=1
            continue
        require(i not in removed,'duplicate target')
        removed.add(i)
        stats[name]+=1
    choices,more=s.partmass(v)
    stats.update(more)
    for (start,coeff),sel in zip(s.parts.values(),choices):
        if sel:
            i=start+sel-1
            require(i not in removed and sel<=len(coeff),'X duplicate or range')
            removed.add(i)
    cols[7]=control_bytes(reject,choices)
    stats.update(omitted=len(removed),controls=len(cols[7]),exceptions=len(reject))
    del s
    flag=0
    if cols[0]:
        try:
            packed=pack_lit(case,cols[0])
            ok=restore_lit(case,packed,cols[2].count(0))==cols[0]
        except (ValueError,TypeError,KeyError,IndexError,OverflowError,StopIteration,struct.error):
            ok=False
        if ok:
            flag=1
            stats.update(lit_original=len(cols[0]),lit_packed=len(packed))
            cols[0]=packed
        else:stats['literal_plain']=1
    q,r=array('Q'),array('Q')
    for j,w in enumerate(v):
        if j not in removed:
            a,b=divmod(w,R)
            q.append(a)
            r.append(b)
    del v,removed
    cols[10]=residues(r,R)
    cols[9],low=mantissas(q)
    blob=lzma.compress(assemble(cols),format=lzma.FORMAT_XZ,
                       filters=[dict(id=lzma.FILTER_LZMA2,preset=6,lc=2,pb=0)])
    return bytes([flag])+blob+low,dict(stats)

def inflate(data,tail=False):
    require(data.startswith(XZ),'XZ signature')
    z=lzma.LZMADecompressor(format=lzma.FORMAT_XZ,memlimit=128<<20)
    raw=z.decompress(data,max_length=MAXRAW+1)
    require(z.eof and len(raw)<=MAXRAW and (tail or not z.unused_data),'truncated, huge or extra XZ data')
    return raw,z.unused_data

def expand_frame(case,R,body):
    """Return one exact pre-XZ D15Q2 frame. No encoder or file state is consulted."""
    require(0<len(body)<=MAXBODY,'stored size')
    if body.startswith(XZ):
        raw=inflate(body)[0]
        fields(raw)
        return raw
    flag=body[0]
    require(flag in (0,1),'D15V3 mode')
    data,low=inflate(body[1:],True)
    cols=fields(data)
    del data
    count=len(cols[9])
    require(count<=MAXSLOTS,'mantissa count')
    if flag:cols[0]=restore_lit(case,cols[0],cols[2].count(0))
    control=cols[7]
    cols[7]=b''
    s=Structure(case,R,cols)
    rules=list(s.equations())
    bad,choices=controls(control,len(rules),s)
    targets=set()
    for j,(_,i,row,_) in enumerate(rules):
        if j not in bad:
            require(i not in targets and row[i],'duplicate or singular pivot')
            targets.add(i)
    for (start,coeff),sel in zip(s.parts.values(),choices):
        if sel:
            i=start+sel-1
            require(sel<=len(coeff) and i not in targets,'X selector')
            targets.add(i)
    require(len(targets)+count==s.fresh,'stored mass count')
    new=zip(unpack(cols[9],low),restore_residues(cols[10],count,R),strict=True)
    v=[]
    for i in range(s.fresh):
        if i in targets:v.append(None)
        else:
            a,r=next(new)
            v.append(a*R+r)
    require(next(new,None) is None,'unconsumed mass')
    for j,(name,i,row,total) in enumerate(rules):
        if j in bad:continue
        require(v[i] is None,'overwritten pivot')
        for k,d in row.items():
            if k!=i:
                require(v[k] is not None,'cyclic or missing dependency')
                total-=v[k]*d
        w,r=divmod(total,row[i])
        require(not r and 0<w<=s.unit,'bad '+name+' solution')
        v[i]=w
    s.partmass(v,choices)
    require(all(w is not None and 0<w<=s.unit for w in v),'restored mass range')
    cols[9]=wplanes(w//R for w in v)
    cols[10]=wplanes(w%R for w in v)
    return assemble(cols)

def line(n):
    return str(n).encode('ascii')+b'\n'

def header(file,magic):
    require(file.readline(8)==magic,'magic')
    ident=file.readline(8)
    case=ident[:-1].decode('ascii')
    require(ident==case.encode()+b'\n' and case in CASES,'case')
    scale=file.readline(24)
    R=int(scale)
    require(scale==line(R) and R>0 and R*72072*10**12<1<<108,'scale')
    return case,R,ident+scale

def read_frame(file):
    digits=file.readline(16)
    n=int(digits)
    require(digits==line(n) and abs(n)<=MAXBODY,'frame length')
    if not n:
        require(not file.read(1),'trailing bytes')
        return 0,b''
    data=file.read(abs(n))
    require(len(data)==abs(n),'short body')
    return n,data

def frames(file):
    """Yield (case, scale, signed compressed length, raw Q2 columns)."""
    case,R,_=header(file,V3)
    while True:
        n,data=read_frame(file)
        if not n:break
        raw=expand_frame(case,R,data)
        require((1 in fields(raw)[2])==(n>0),'wrong partial sign')
        yield case,R,n,raw

def hexsha(data):
    return hashlib.sha256(data).hexdigest()

def transcode(reader,writer=None,*,restore=False,emit=None,verify_xz=True):
    """Stream Q2 to V3 or V3 to Q2. A missing writer only counts and hashes."""
    src,dst=(V3,Q2) if restore else (Q2,V3)
    case,R,suffix=header(reader,src)
    source=hashlib.sha256(src+suffix)
    packed=hashlib.sha256()
    unpacked=hashlib.sha256()
    oldsize=len(src+suffix)
    newsize=0
    tally=Counter()
    def write(block):
        nonlocal newsize
        packed.update(block)
        newsize+=len(block)
        if writer is not None:require(writer.write(block)==len(block),'short write')
    write(dst+suffix)
    for idx in itertools.count():
        n,data=read_frame(reader)
        oldsize+=len(line(n))+len(data)
        source.update(line(n))
        source.update(data)
        if not n:
            write(line(0))
            break
        if restore:
            raw=expand_frame(case,R,data)
            chosen=lzma.compress(raw,format=lzma.FORMAT_XZ,preset=6)
            require(inflate(chosen)[0]==raw,'repacked frame mismatch')
            stats={}
        else:
            raw=inflate(data)[0]
            cand,stats=compact_frame(case,R,raw)
            # Mandatory direct test of the candidate, even if the frame will fall back.
            check=expand_frame(case,R,cand)
            require(check==raw,'candidate column difference')
            stats['candidate_bytes']=len(cand)
            use=len(cand)<len(data)
            chosen=cand if use else data
            if not use:
                stats['fallback']=1
                require(expand_frame(case,R,chosen)==raw,'fallback column difference')
            if verify_xz:
                # The format promises column equality. XZ identity is measured separately.
                packed_again=lzma.compress(check,format=lzma.FORMAT_XZ,preset=6)
                stats['original_xz_equal']=int(packed_again==data)
                del packed_again
            if use:
                tally['omitted']+=stats['omitted']
                tally['controls']+=stats['controls']
            else:tally['fallback']+=1
            del check,cand
        require((1 in fields(raw)[2])==(n>0),'inconsistent partial sign')
        m=len(chosen) if n>0 else -len(chosen)
        # Test the serialized line and body as one frame, including its sign.
        stream=io.BytesIO(line(m)+chosen)
        mm,test=read_frame(stream)
        require(mm==m and test==chosen and not stream.read(1),'serialization')
        write(line(m))
        write(chosen)
        unpacked.update(struct.pack('<q',len(raw) if n>0 else -len(raw)))
        unpacked.update(raw)
        tally['frames']+=1
        tally['raw_bytes']+=len(raw)
        tally['original_xz_equal']+=stats.get('original_xz_equal',0)
        if emit:
            emit(dict(event='frame',case=case,index=idx,old=n,new=m,raw=len(raw),
                      raw_sha256=hexsha(raw),old_sha256=hexsha(data),new_sha256=hexsha(chosen),
                      column_equal=True,details=stats))
        del raw,data,chosen,stream,test
    require(tally['frames']>0,'empty stream')
    return dict(event='file',case=case,scale=R,source=[oldsize,source.hexdigest()],
                output=[newsize,packed.hexdigest()],saved=oldsize-newsize,
                framed_raw_sha256=unpacked.hexdigest(),**tally)
