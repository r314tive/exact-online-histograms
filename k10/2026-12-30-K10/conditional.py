"""C6, conditional coding by exact integer intervals.

Keep the XZ prefix of every V3 frame and its ordinary mantissas except
for a deterministic pair in each free PARTIAL row. Decode these first.
The same cross-frame sums used by R4 then fix a one-dimensional fibre.
Only the ordinal of its actual point must be transmitted.
"""
from pathlib import Path
from array import array
import math,sys,io,functools
sys.path.insert(0,str(Path(__file__).resolve().parent))
import shared as L
from shared import dv,need,digest
import layers
MAGIC=b'D15C6\n'
BLOCK=256

def pick(lengths,coeff):
    # Maximize the bit length of the largest attainable contribution.
    # Among coprime partners prefer another large contribution.
    need(len(lengths)==len(coeff) and min(coeff)>0,'input dimensions')
    def key(i):return (lengths[i]+coeff[i].bit_length(),lengths[i],-i)
    available=[i for i,n in enumerate(lengths) if n>1]
    need(available,'no mantissa')
    i=max(available,key=key)
    if len(available)==1:return i,None
    j=max((j for j in available if j!=i),
          key=lambda j:(math.gcd(coeff[i],coeff[j])==1,key(j)))
    return i,j


def interval(a,b,X,Y,amount):
    """Describe all points of ax+by=amount with 0<=x<X and 0<=y<Y.
    Output (first x, positive x step, fibre cardinality)."""
    need(min(a,b,X,Y)>0 and amount>=0,'invalid box')
    g=math.gcd(a,b)
    v,r=divmod(amount,g)
    need(not r,'incompatible modulus')
    u=a//g;step=b//g
    lo=max(0,(v-step*(Y-1)+u-1)//u)
    hi=min(X-1,v//u)
    start=lo if step==1 else lo+(v*pow(u,-1,step)-lo)%step
    need(start<=hi,'empty fibre')
    return start,step,(hi-start)//step+1


def worst(a,b,X,Y):
    g=math.gcd(a,b)
    return 1+min((X-1)//(b//g),(Y-1)//(a//g))


def pack(items):
    product=1
    code=0
    for radix,digit in items:
        need(0<=digit<radix,'bad ordinal')
        code=radix*code+digit
        product*=radix
    return code.to_bytes(((product-1).bit_length()+7)//8,'little')


def unpack(radices,stream):
    product=math.prod(radices)
    need(min(radices,default=1)>0,'invalid radix')
    count=((product-1).bit_length()+7)//8
    block=stream.read(count)
    need(len(block)==count,'prefix too short')
    value=int.from_bytes(block,'little')
    need(value<product,'invalid ordinal block')
    out=[]
    for n in reversed(radices):
        value,x=divmod(value,n)
        out.append(x)
    need(value==0,'extra digits')
    return out[::-1]


def mapping(rows,lengths,C):
    cuts={}
    plans=[]
    for key,start,co,old,_,base in rows:
        if old:
            plans.append((key,start,co,old,None))
            C['old']+=1
            continue
        lens=lengths[base:base+len(co)]
        i,j=pick(lens,co)
        for h in (i,j):
            if h is not None:
                pos=base+h
                need(pos not in cuts and lens[h]>1,'bad pair')
                cuts[pos]=lens[h]-1
        a,X=co[i],1<<(lens[i]-1)
        b,Y=(co[j],1<<(lens[j]-1)) if j is not None else (1,1)
        r=(worst(a,b,X,Y)-1).bit_length()
        width=X.bit_length()+Y.bit_length()-2
        u,t,_=layers.plan(lens,co)
        baseline=u.bit_count()+t.bit_count()
        need(width-r>=baseline,'pair below the fixed-mask optimum',key)
        C['fixed']+=baseline
        C['uniform']+=width-r
        C['raw']+=width
        C['rows']+=1
        if j is None:C['single']+=1
        plans.append((key,start,co,0,(base+i,base+j if j is not None else None,a,b,X,Y)))
    return cuts,plans


def restore_base(lens,tail,cuts):
    for i in cuts:lens[i]=1
    q=array('Q',dv.unpack(lens,tail))
    for i,w in cuts.items():q[i]=1<<w
    return q


class Conditional(L.Ledger):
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
        cuts,plans=mapping(rows,cols[9],self.details)
        refill=None if writing else lambda lens,low:restore_base(lens,low,cuts)
        v,r,q=L.numbers(self.R,self.unit,s.fresh,commands,omitted,{},cols,tail,True,refill)
        self.observe(s,cols,v)
        for key,start,co,old,plan in plans:
            need(key not in self.pending,'multiple PARTIAL groups for a context')
            need(key==dv.canonical(self.c,key[:5],key[5:]),'wrong frame of reference')
            subtotal=sum(v[start+i]*m for i,m in enumerate(co) if i+1!=old)
            if old:
                self.pending[key]=subtotal,co[old-1],None
                continue
            i,j,a,b,X,Y=plan
            subtotal-=self.R*(a*(q[i]-X)+(b*(q[j]-Y) if j is not None else 0))
            self.pending[key]=subtotal,None,(len(self.frames),plan)
        self.frames.append((positive,prefix,cols[9],q,cuts))

    def resolve(self,batch,stream,writing):
        if writing:
            stream.write(pack((row[0],row[1]) for row in batch))
            digits=[row[1] for row in batch]
        else:
            digits=unpack([row[0] for row in batch],stream)
        self.details['blocks']+=1
        for (n,_,total,x0,step,q,plan),digit in zip(batch,digits,strict=True):
            i,j,a,b,X,Y=plan
            x=x0+step*digit
            y,r=divmod(total-a*x,b)
            need(0<=x<X and 0<=y<Y and not r and digit<n,'bad pair inverse')
            need(q[i]==X+(x if writing else 0),'first base')
            q[i]=1 if writing else X+x
            if j is not None:
                need(q[j]==Y+(y if writing else 0),'second base')
                q[j]=1 if writing else Y+y
            else:need(y==0,'single marker')

    def finish(self,writing,extra):
        need(set(self.read)==set(self.pending),'unexpected read / partial support')
        known={}
        stream=io.BytesIO(extra)
        batch=[]
        for key in sorted(self.pending,key=len):
            incoming,label=self.entry(key,known)
            amount=incoming-self.read[key]
            self.details[label]+=1
            need(0<amount<=incoming<=self.unit,'impossible row sum')
            subtotal,coef,target=self.pending[key]
            if target is None:L.solve(amount,subtotal,coef,self.unit)
            else:
                f,plan=target
                i,j,a,b,X,Y=plan
                q=self.frames[f][3]
                total,r=divmod(amount-subtotal,self.R)
                need(r==0,'row residue')
                x0,step,n=interval(a,b,X,Y,total)
                digit=(q[i]-X-x0)//step if writing else None
                self.details['individual']+=(n-1).bit_length()
                self.details['improved']+=int((n-1).bit_length()<(worst(a,b,X,Y)-1).bit_length())
                batch.append((n,digit,total,x0,step,q,plan))
                if len(batch)==BLOCK:
                    self.resolve(batch,stream,writing)
                    batch.clear()
            known[key]=amount
        if batch:self.resolve(batch,stream,writing)
        need(self.details['old']+self.details['rows']==len(known),'row count')
        need(writing or not stream.read(1),'trailing conditional data')
        self.details['suffix']=stream.tell()
        return stream.getvalue() if writing else b''

    def produce(self,output,writing):
        for positive,prefix,full,q,cuts in self.frames:
            widths=bytearray(full)
            if writing:
                for i in cuts:widths[i]=1
            actual,tail=dv.mantissas(q)
            need(widths==actual,'bit length')
            size=len(prefix)+len(tail)
            output.write(dv.line(size if positive else -size))
            output.write(prefix)
            output.write(tail)
        output.write(b'0\n')


def convert(data,case,writing):
    f=io.BytesIO(data)
    k,r,header=dv.header(f,dv.V3 if writing else MAGIC)
    pin=L.PIN[k]
    need(k==case and r==pin['scale'],'case or unit')
    if writing:need([len(data),digest(data)]==pin['packed'],'V3 source')
    out=io.BytesIO()
    out.write((MAGIC if writing else dv.V3)+header)
    book=Conditional(k,r)
    for _ in range(pin['frames']):
        n,body=dv.read_frame(f)
        need(n!=0,'premature terminator')
        book.frame(body,n>0,writing)
    need(f.read(2)==b'0\n','frame terminator')
    extra=f.read()
    need(not writing or not extra,'trailing V3 bytes')
    result=book.finish(writing,extra)
    book.produce(out,writing)
    out.write(result)
    final=out.getvalue()
    a,b=(data,final) if writing else (final,data)
    need([len(a),digest(a)]==pin['packed'],'V3 identity')
    need(len(b)<=len(a),'no compression')
    return final,dict(book.details)

