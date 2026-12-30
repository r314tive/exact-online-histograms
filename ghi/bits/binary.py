"""D15B5. Bit projections with the original D15V3 structural data.

The encoder never uses the uncompressed mantissa contents in selecting
erasures. The decoder recovers the bits by triangular scalar equations.
"""
import io,sys
from array import array
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import shared as L
from shared import dv,need,digest
import layers

MAGIC=b'D15B5\n'

def mapping(rows,lengths,tally):
    masks={}
    work=[]
    for key,start,co,old,pick,base in rows:
        if old:
            work.append((key,start,co,old,None))
            tally['old']+=1
            continue
        lens=lengths[base:base+len(co)]
        a,b,ops=layers.plan(lens,co)
        refs=[]
        for i,mask,odd,s in ops:
            j=base+i
            need(j not in masks,'overlap')
            masks[j]=mask
            refs.append((j,mask,odd,s))
        bits=a.bit_count()+b.bit_count()
        width=lens[pick]-1 if pick is not None else 0
        need(bits>=width and sum(mask.bit_count() for _,mask,_,_ in refs)==bits,'width')
        tally['whole']+=width
        tally['bits']+=bits
        tally['double']+=(a&b).bit_count()
        tally['rows']+=1
        tally['groups']+=len(layers.islands(a|b))
        work.append((key,start,co,0,(a,b,refs)))
    return masks,work

def unpack_masked(lengths,low,masks):
    for j,m in masks.items():
        lengths[j]-=m.bit_count()
        need(lengths[j]>=1,'leading bit')
    q=array('Q',dv.unpack(lengths,low))
    for j,m in masks.items():
        q[j]=layers.scatter(q[j],m)
        need(q[j].bit_length()==lengths[j]+m.bit_count() and not q[j]&m,'unpacking')
    return q

class Binary(L.Ledger):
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
        masks,work=mapping(rows,cols[9],self.details)
        refill=None if writing else lambda lens,low:unpack_masked(lens,low,masks)
        v,r,q=L.numbers(self.R,self.unit,s.fresh,commands,omitted,{},cols,tail,True,refill)
        self.observe(s,cols,v)
        for key,start,co,old,plan in work:
            need(key not in self.pending,'multiple PARTIAL groups for a context')
            need(key==dv.canonical(self.c,key[:5],key[5:]),'wrong frame of reference')
            subtotal=sum(v[start+i]*m for i,m in enumerate(co) if i+1!=old)
            if old:
                self.pending[key]=subtotal,co[old-1],None
                continue
            a,b,refs=plan
            if writing:
                subtotal-=self.R*sum(odd*((q[j]&m)<<sft) for j,m,odd,sft in refs)
            self.pending[key]=subtotal,None,(len(self.frames),a,b,refs)
        self.frames.append((positive,prefix,cols[9],q,masks))

    def finish(self,writing):
        need(set(self.read)==set(self.pending),'unexpected read / partial support')
        known={}
        for key in sorted(self.pending,key=len):
            incoming,label=self.entry(key,known)
            amount=incoming-self.read[key]
            self.details[label]+=1
            need(0<amount<=incoming<=self.unit,'impossible row sum')
            subtotal,coef,target=self.pending[key]
            if target is None:
                L.solve(amount,subtotal,coef,self.unit)
            else:
                i,a,b,refs=target
                q=self.frames[i][3]
                total,r=divmod(amount-subtotal,self.R)
                need(r==0,'row residue')
                x,y=layers.decode(a,b,total)
                need(x+3*y==total and not x&~a and not y&~b,'residual')
                for j,mask,odd,s in refs:
                    v=((x if odd==1 else y)>>s)&mask
                    if writing:need(q[j]&mask==v,'not equal to original')
                    else:
                        need(q[j]&mask==0,'changed placeholder')
                        q[j]|=v
            known[key]=amount
        need(self.details['old']+self.details['rows']==len(known),'row count')

    def produce(self,output,writing):
        for positive,prefix,full,q,masks in self.frames:
            widths=bytearray(full)
            if writing:
                for i,m in masks.items():
                    q[i]=layers.drop(q[i],m)
                    widths[i]-=m.bit_count()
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
    book=Binary(k,r)
    while True:
        n,body=dv.read_frame(f)
        if not n:break
        book.frame(body,n>0,writing)
    need(len(book.frames)==pin['frames'],'frame count')
    book.finish(writing)
    book.produce(out,writing)
    result=out.getvalue()
    a,b=(data,result) if writing else (result,data)
    need([len(a),digest(a)]==pin['packed'],'V3 identity')
    need(len(b)<=len(a),'no compression')
    return result,dict(book.details)

