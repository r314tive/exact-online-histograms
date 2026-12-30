"""Reversible fixed and conditional high-digit codes for the frozen V3 data.

T7 uses an optimal fixed number of bits for each free row independently.
U8 is a different experiment: the decoder learns the length after reading
the lows. It shares a code across small blocks of conditional digits.
Neither mode consults a hint file or a table of original totals.
"""
from pathlib import Path
import io,math,sys
from array import array
sys.path.insert(0,str(Path(__file__).resolve().parent))
import shared as L
from shared import dv,need,digest
import layers,rates,ranks,cuts,conditional
FIXED=b'D15T7\n'
VARIABLE=b'D15U8\n'


def shape(lens,co):
    return [(a,n-1) for a,n in zip(co,lens,strict=True) if n>1]


def choose(lens,co,adaptive):
    a,b,ops=layers.plan(lens,co)
    k=a.bit_count()+b.bit_count()
    fields=shape(lens,co)
    if adaptive:
        h=k-6
        if h>=1 and any(a==1 and d>=h for a,d in fields) and all(layers.shift(a)<=h for a,d in fields):
            return k,h,0
    else:
        best,depth=cuts.formula(fields,k)
        if best>k:return k,k-depth,best
    return k,0,(a,b,ops)


def refill(short,tail,full,masks):
    q=array('Q',dv.unpack(short,tail))
    for j,(n,d) in enumerate(zip(full,short,strict=True)):
        if n==d:continue
        if j in masks:q[j]=layers.scatter(q[j],masks[j])
        else:q[j]^=(1<<(n-1))|(1<<(d-1))
        need(q[j].bit_length()==n,'short field')
    return q


def reduced(x,d,mask):
    return layers.drop(x,mask) if mask else (1<<(d-1))|(x&((1<<(d-1))-1))


class Decoder(L.Ledger):
    def __init__(self,k,r,adaptive):
        super().__init__(k,r)
        self.adaptive=adaptive

    def frame(self,body,positive,writing):
        need(body and body[0] in (0,1),'unsupported frame')
        data,tail=dv.inflate(body[1:],True)
        prefix=body[:len(body)-len(tail)]
        cols=dv.fields(data)
        del data
        need((1 in cols[2])==positive,'partial sign')
        if body[0]:cols[0]=dv.restore_lit(self.case,cols[0],cols[2].count(0))
        s=dv.Structure(self.case,self.R,cols)
        commands,omitted,_,rows=L.analyze(s,cols)
        # Exclude every PARTIAL coordinate from the equations for
        # individual non-PARTIAL pivots, even for an encoding pass.
        part=bytearray(s.fresh)
        for key,start,co,old,pick,base in rows:
            part[start:start+len(co)]=b'\1'*len(co)
        need(all(not part[j] for _,row,_ in commands for j in row),'partial pivot input')
        full=cols[9]
        short=bytearray(full)
        masks={}
        plans=[]
        for key,start,co,old,_,base in rows:
            if old:
                self.details['old']+=1
                plans.append(None)
                continue
            lens=full[base:base+len(co)]
            k,h,p=choose(lens,co,self.adaptive)
            self.details['rows']+=1
            self.details['input']+=sum(max(0,n-1) for n in lens)
            self.details['b5']+=k
            if h:
                fields=shape(lens,co)
                anchor,low,high,_=rates.split(fields,h)
                low[anchor]=0
                cur=iter(low)
                for i,n in enumerate(lens):
                    if n>1:short[base+i]=next(cur)+1
                n=sum(d for _,a,d in high)
                self.details['high']+=1
                self.details['removed']+=h+n
                if not self.adaptive:
                    need(k<p<=h+n,'fixed choice')
                    self.details['extra']+=p-k
                plans.append((h,base,co,h+n-p))
            else:
                a,b,ops=p
                for i,m,odd,shift in ops:
                    j=base+i
                    need(j not in masks,'mask overlap')
                    short[j]-=m.bit_count()
                    masks[j]=m
                self.details['removed']+=k
                plans.append((0,base,a,b,ops))
        need(all(1<=n<=m if m else n==0 for n,m in zip(short,full,strict=True)),'widths')
        restore=None if writing else lambda lens,low:refill(short,low,full,masks)
        v,r,q=L.numbers(self.R,self.unit,s.fresh,commands,omitted,{},cols,tail,True,restore)
        for (key,start,co,old,_,base),plan in zip(rows,plans,strict=True):
            need(key not in self.pending,'multiple PARTIAL groups for a context')
            need(key==dv.canonical(self.c,key[:5],key[5:]),'wrong frame of reference')
            if old:
                subtotal=sum(v[start+i]*m for i,m in enumerate(co) if i+1!=old)
                self.pending[key]=subtotal,co[old-1],None
            else:
                # The amount supplied to the rank decoder must be obtained
                # entirely from retained fields, never from a hidden digit.
                subtotal=0
                for i,m in enumerate(co):
                    j=base+i
                    n,d=full[j],short[j]
                    x=q[j]
                    if n!=d:
                        if plan[0]:
                            x=(1<<(n-1))|(x&((1<<(d-1))-1))
                        else:x&=~masks[j]
                    if not writing:need(x==q[j],'nonzero hole')
                    subtotal+=m*(self.R*x+r[j])
                self.pending[key]=subtotal,len(self.frames),plan
            v[start:start+len(co)]=[None]*len(co)
        self.observe(s,cols,v)
        self.frames.append((positive,prefix,full,short,q,masks))


    def finish(self,writing,extra):
        need(set(self.read)==set(self.pending),'unexpected read / partial support')
        known={}
        stream=io.BytesIO(extra)
        batch=[]
        size=0
        def flush():
            nonlocal size
            if not batch:return
            if writing:
                digits=[it[1] for it in batch]
                stream.write(conditional.pack((it[0],it[1]) for it in batch))
            else:
                digits=conditional.unpack([it[0] for it in batch],stream)
            for (bound,_,table,upper,u,q,slots),digit in zip(batch,digits,strict=True):
                need(digit<bound,'ordinal')
                back=table.unrank(upper,digit)
                erased=[0]*len(slots)
                erased[table.anchor]=u
                for (i,a,d),x in zip(table.high,back,strict=True):
                    erased[i]|=x<<table.low[i]
                for i,j in enumerate(slots):
                    d=table.box[i][1]
                    lost=erased[i]
                    if writing:
                        keep=0 if i==table.anchor else table.low[i]
                        need(q[j]-(1<<d)-(q[j]&((1<<keep)-1))==lost,'source high mismatch')
                    else:
                        need(not q[j]&lost and 0<=lost<1<<d,'invalid digit')
                        q[j]|=lost
            self.details['blocks']+=1
            self.details['rankBits']+=(math.prod(it[0] for it in batch)-1).bit_length()
            batch.clear()
            size=0
        for key in sorted(self.pending,key=len):
            incoming,label=self.entry(key,known)
            amount=incoming-self.read[key]
            self.details[label]+=1
            need(0<amount<=incoming<=self.unit,'impossible row sum')
            subtotal,i,plan=self.pending[key]
            if plan is None:
                L.solve(amount,subtotal,i,self.unit)
            else:
                f=self.frames[i]
                full,q=f[2],f[4]
                total,r=divmod(amount-subtotal,self.R)
                need(r==0 and total>=0,'unrecoverable row total')
                if not plan[0]:
                    _,base,a,b,ops=plan
                    x,y=layers.decode(a,b,total)
                    for p,m,odd,s in ops:
                        j=base+p
                        value=((x if odd==1 else y)>>s)&m
                        if writing:need(q[j]&m==value,'mask mismatch')
                        else:
                            need(q[j]&m==0,'bad bit placeholder')
                            q[j]|=value
                else:
                    h,base,co,cost=plan
                    slots=[base+j for j in range(len(co)) if full[base+j]>1]
                    box=shape(full[base:base+len(co)],co)
                    table=ranks.Table(box,h)
                    upper,u=divmod(total,1<<h)
                    if self.adaptive:
                        j=len(table.high)-1
                        if j>=0:
                            a,d=table.pieces[j]
                            radix=sum(table.ways(j,upper-a*m) for m in range(1<<d))
                        else:radix=int(upper==0)
                        need(0<radix<=1<<table.high_cost,'empty support')
                    else:
                        need(table.high_cost==cost,'certified fixed cost')
                        radix=1<<cost
                    rank=None
                    if writing:
                        values=[q[j]-(1<<d) for j,(a,d) in zip(slots,box,strict=True)]
                        high=[values[i]>>table.low[i] for i,a,d in table.high]
                        rank=table.rank(high)
                    # Memory boundary is a deterministic function of the shape.
                    # All encoders use the same test, independent of digit data.
                    size+=sum(map(len,table.before))
                    batch.append((radix,rank,table,upper,u,q,slots))
                    if len(batch)==256 or size>=12_000_000:flush()
            known[key]=amount
        flush()
        need(self.details['rows']+self.details['old']==len(known),'counts')
        need(writing or not stream.read(1),'trailing suffix')
        self.details['bytes']=stream.tell()
        self.details['saved']=self.details['removed']-self.details['rankBits']
        if not self.adaptive:
            need(self.details['saved']==self.details['b5']+self.details['extra'],'minimum')
        return stream.getvalue() if writing else b''

    def produce(self,output,writing):
        for positive,prefix,full,short,q,masks in self.frames:
            if writing:
                for j,(n,d) in enumerate(zip(full,short,strict=True)):
                    if n!=d:q[j]=reduced(q[j],d,masks.get(j,0))
            actual,tail=dv.mantissas(q)
            need(actual==(short if writing else full),'restored field width')
            n=len(prefix)+len(tail)
            output.write(dv.line(n if positive else -n))
            output.write(prefix)
            output.write(tail)
        output.write(b'0\n')


def convert(raw,case,writing,adaptive=False):
    f=io.BytesIO(raw)
    magic=VARIABLE if adaptive else FIXED
    k,r,header=dv.header(f,dv.V3 if writing else magic)
    pin=L.PIN[k]
    need(k==case and r==pin['scale'],'case or unit')
    if writing:need([len(raw),digest(raw)]==pin['packed'],'V3 source')
    out=io.BytesIO()
    out.write((magic if writing else dv.V3)+header)
    book=Decoder(k,r,adaptive)
    for _ in range(pin['frames']):
        n,body=dv.read_frame(f)
        need(n!=0,'premature terminator')
        book.frame(body,n>0,writing)
    need(f.read(2)==b'0\n','frame terminator')
    extra=f.read()
    need(not writing or not extra,'trailing V3 bytes')
    suffix=book.finish(writing,extra)
    book.produce(out,writing)
    out.write(suffix)
    final=out.getvalue()
    a,b=(raw,final) if writing else (final,raw)
    need([len(a),digest(a)]==pin['packed'],'V3 identity')
    need(len(b)<=len(a),'no compression')
    return final,dict(book.details)

