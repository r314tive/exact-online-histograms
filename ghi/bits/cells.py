"""D15J9: an exact index over all PARTIAL columns in a single case.

This optional experiment requires the companion C++17/GMP program.
The statistical model is specified in the note. Run only on the pinned data.
The encoder, decoder and row calculations do not consult any rank hints.
"""
from pathlib import Path
from array import array
from collections import Counter
import argparse,io,json,struct,subprocess,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import shared as L
from shared import dv,need,digest
import replay
MAGIC=b'D15J9\n'
U=struct.Struct('<Q')
ROW=struct.Struct('<BBQ')
ITEM=struct.Struct('<BBQ')
CARDS=struct.Struct('<5Q')


def native(binary,mode,data):
    if not binary.is_file():raise ValueError('compile cells.cpp first')
    proc=subprocess.run([str(binary.resolve()),mode],input=data,capture_output=True)
    need(proc.returncode==0 and not proc.stderr,'cells failure',mode,proc.returncode,proc.stderr[:600])
    return proc.stdout


def nat(buf):
    size=U.unpack(buf.read(8))[0]
    block=buf.read(size)
    need(size==len(block) and block[-1]!=0,'product length')
    return block


def fields(lens,low,full):
    out=array('Q',dv.unpack(lens,low))
    for j,(n,d) in enumerate(zip(full,lens,strict=True)):
        if n!=d:
            need(d==1 and out[j]==1,'field width')
            out[j]=1<<(n-1)
    return out


class Joint(L.Ledger):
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
        full=cols[9]
        short=bytearray(full)
        part=bytearray(s.fresh)
        for key,start,co,old,_,base in rows:
            part[start:start+len(co)]=b'\1'*len(co)
            for j in range(base,base+len(co)-int(old!=0)):
                if full[j]>1:short[j]=1
        need(all(not part[j] for _,row,_ in commands for j in row),'partial pivot input')
        refill=None if writing else lambda lens,low:fields(short,low,full)
        v,r,q=L.numbers(self.R,self.unit,s.fresh,commands,omitted,{},cols,tail,True,refill)
        # Compare V3's *local* inversion with the global ledger on every
        # prior pivot. Equality is a checked property of this corpus.
        if writing and any(row[3] for row in rows):
            sel=bytes(row[3] for row in rows)
            need(list(s.parts)==[row[0] for row in rows],'selector order')
            s.partmass(v,sel)
        for key,start,co,old,_,base in rows:
            need(key not in self.pending,'multiple PARTIAL groups for a context')
            need(key==dv.canonical(self.c,key[:5],key[5:]),'wrong frame of reference')
            need(all(a>0 and 120%a==0 for a in co) and self.R%120==0,'scales')
            local=None
            if old and writing:local=sum(v[start+i]*a for i,a in enumerate(co))
            pivot=co[old-1] if old else 0
            rest=co[:old-1]+co[old:] if old else co
            subtotal=0
            for i,a in enumerate(rest):
                j=base+i
                n=full[j]
                lower=1<<(n-1) if n else 0
                upper=(1<<n)-1
                need(0<self.R*lower+r[j] and self.R*upper+r[j]<=self.unit,'clipped endpoint')
                subtotal+=a*(self.R*lower+r[j])
                if not writing:need(q[j]==lower,'visible variable digit')
            self.pending[key]=len(self.frames),base,rest,pivot,subtotal,local
            v[start:start+len(co)]=[None]*len(co)
        self.observe(s,cols,v)
        self.frames.append((positive,prefix,full,short,q))

    def packet(self,writing):
        need(set(self.read)==set(self.pending),'unexpected read / partial support')
        buf=bytearray(U.pack(len(self.pending)))
        known={}
        for key in sorted(self.pending,key=len):
            incoming,label=self.entry(key,known)
            amount=incoming-self.read[key]
            self.details[label]+=1
            need(0<amount<=incoming<=self.unit,'illegal balance')
            f,base,co,pivot,fixed,local=self.pending[key]
            _,_,full,_,q=self.frames[f]
            rem=amount-fixed
            if pivot:
                self.details['prior']+=1
                need(not writing or local==amount,'local/global disagreement')
                need(rem>=1 and rem%pivot==0 and self.R%pivot==0,'prior slot')
                total=(rem-1)//self.R
            else:
                self.details['free']+=1
                total,y=divmod(rem,self.R)
                need(total>=0 and y==0,'free remainder')
            count=0;mass=0
            head=len(buf)
            buf.extend(ROW.pack(0,int(bool(pivot)),total))
            for i,a in enumerate(co):
                j=base+i
                d=full[j]-1
                if d<=0:continue
                count+=1
                self.details['priorInput' if pivot else 'freeInput']+=d
                if writing:
                    x=q[j]-(1<<d)
                    need(0<=x<1<<d,'input mantissa')
                    mass+=a*x
                    buf.extend(ITEM.pack(a,d,x))
                    q[j]=1
                else:buf.extend((a,d))
            if pivot and total:
                count+=1
                if writing:
                    need(total>=mass,'negative slack')
                    buf.extend(ITEM.pack(1,total.bit_length(),total-mass))
                else:buf.extend((1,total.bit_length()))
            elif writing:need(mass==total,'source sum')
            need(count<=127,'arity')
            buf[head]=count
            known[key]=amount
        self.resolved=known
        return buf

    def apply(self,binary,writing,extra):
        buf=self.packet(writing)
        if not writing:buf.extend(extra)
        result=io.BytesIO(native(binary,'encode' if writing else 'decode',buf))
        free,old,cost,prior,minimum=CARDS.unpack(result.read(CARDS.size))
        product=nat(result)
        bits=(int.from_bytes(product,'little')-1).bit_length()
        need((free,old)==(self.details['free'],self.details['prior']),'roster')
        need(minimum==bits and minimum<=cost+prior and
             cost<=self.details['freeInput'] and prior<=self.details['priorInput'],'lengths')
        self.details.update(fixedFree=cost,fixedPrior=prior,joint=minimum)
        if writing:
            suffix=result.read()
            need(len(suffix)==(minimum+7)//8,'index size')
        else:
            suffix=b''
            for key in sorted(self.pending,key=len):
                f,base,co,pivot,fixed,local=self.pending[key]
                _,_,full,_,q=self.frames[f]
                mass=0
                for i,a in enumerate(co):
                    j=base+i
                    d=full[j]-1
                    if d<=0:continue
                    x=U.unpack(result.read(8))[0]
                    need(x<1<<d and q[j]==1<<d,'invalid output digit')
                    q[j]|=x
                    mass+=a*x
                # Check all decoded equalities again using integer weights.
                amount=self.resolved[key]
                if not pivot:
                    need(amount==fixed+mass*self.R,'decoded equality')
                else:
                    z=L.solve(amount,fixed+mass*self.R,pivot,self.unit)
                    last=(amount-fixed-1)//self.R
                    slack=U.unpack(result.read(8))[0] if last else 0
                    need(last==slack+mass and 0<z<=self.unit,'decoded slack')
            need(not result.read(1),'extra output data')
        return product,suffix

    def produce(self,output,writing):
        for positive,prefix,full,short,q in self.frames:
            widths,tail=dv.mantissas(q)
            need(widths==(short if writing else full),'field sizes')
            n=len(prefix)+len(tail)
            output.write(dv.line(n if positive else -n))
            output.write(prefix)
            output.write(tail)
        output.write(b'0\n')


def convert(raw,case,binary,writing):
    f=io.BytesIO(raw)
    k,r,header=dv.header(f,dv.V3 if writing else MAGIC)
    pin=L.PIN[k]
    need(k==case and r==pin['scale'],'case or unit')
    if writing:need([len(raw),digest(raw)]==pin['packed'],'V3 source')
    out=io.BytesIO()
    out.write((MAGIC if writing else dv.V3)+header)
    book=Joint(k,r)
    for _ in range(pin['frames']):
        n,body=dv.read_frame(f)
        need(n!=0,'premature terminator')
        book.frame(body,n>0,writing)
    need(f.read(2)==b'0\n','frame terminator')
    extra=f.read()
    need(not writing or not extra,'trailing V3 data')
    product,suffix=book.apply(binary,writing,extra)
    book.produce(out,writing)
    out.write(suffix)
    final=out.getvalue()
    a,b=(raw,final) if writing else (final,raw)
    need([len(a),digest(a)]==pin['packed'],'V3 identity')
    need(len(b)<=len(a),'no compression')
    return final,dict(book.details),product


def joint(binary,products):
    buf=bytearray(U.pack(7))
    lo=hi=1
    shift=0
    for p in products:
        buf.extend(U.pack(len(p)))
        buf.extend(p)
        value=int.from_bytes(p,'little')
        e=max(0,value.bit_length()-192)
        lo*=value>>e
        hi*=(value+(1<<e)-1)>>e
        shift+=e
    data=io.BytesIO(native(binary,'joint',buf))
    b=U.unpack(data.read(8))[0]
    group=nat(data)
    total=int.from_bytes(group,'little')
    need(not data.read(1) and len(products)==7,'joint group')
    need((lo<<shift)<=total<=(hi<<shift),'leading products')
    need(((lo<<shift)-1).bit_length()==b==((hi<<shift)-1).bit_length(),'joint rounding')
    print('PRODUCT',b,(b+7)//8,digest(group),lo,hi,shift)
    return b


def check_prefix(k,raw,new,suffix):
    src,dst=io.BytesIO(raw),io.BytesIO(new)
    need(dv.header(src,dv.V3)==dv.header(dst,MAGIC),'header')
    header_delta=0
    raw_bits=0
    for _ in range(L.PIN[k]['frames']):
        n,x=dv.read_frame(src)
        m,y=dv.read_frame(dst)
        need(n*m>0,'frame sign')
        tail=dv.inflate(x[1:],True)[1]
        head=len(x)-len(tail)
        need(x[:head]==y[:head],'modified XZ prefix')
        header_delta+=len(str(n))-len(str(m))
        raw_bits+=8*(abs(n)-abs(m))
    need(src.read()==b'0\n' and dst.read(2)==b'0\n' and len(dst.read())==suffix,'terminator')
    need(len(raw)-len(new)==header_delta+raw_bits//8-suffix,'size equation')
    return header_delta,raw_bits


def run(binary,path=None,data=None,pack=None,restore=None):
    if data is None and path is None:
        if (HERE/'j9').is_dir():data=HERE/'j9'
        else:path=replay.FULL
    if pack is not None:pack.mkdir()
    if restore is not None:restore.mkdir()
    products=[]
    total=Counter()
    for k in replay.ORDER:
        if data is None:
            with replay.archive(path) as z:raw=z.read('codec/data/'+k+'.d15v3')
            new,c,product=convert(raw,k,binary,True)
            orig,d,other=convert(new,k,binary,False)
            need(orig==raw,'not the original V3',k)
        else:
            new=(data/(k+'.d15j9')).read_bytes()
            raw,d,other=convert(new,k,binary,False)
            if path:
                with replay.archive(path) as z:
                    need(raw==z.read('codec/data/'+k+'.d15v3'),'not the original V3',k)
            again,c,product=convert(raw,k,binary,True)
            need(again==new,'not the same J9',k)
        need(c==d and product==other,'repeat mismatch',k)
        n=(c['joint']+7)//8
        shift,lower=check_prefix(k,raw,new,n)
        c.update(suffix=n,header=shift,lowBytes=lower//8,bytes=len(new))
        replay.save(pack,k,'j9',new)
        replay.save(restore,k,'v3',raw)
        products.append(product)
        total.update(c)
        print(replay.line(k,'J9',c))
        print('IDENTICAL',k,digest(new),digest(raw),digest(product),flush=True)
    b=joint(binary,products)
    print(replay.line('TOTAL','J9',total))
    need(total['free']==305661 and total['prior']==13929 and
         total['priorInput']+total['freeInput']==399254610 and total['freeInput']==388667689,
         'unexpected input count')
    need(b<=total['joint']<=b+6 and total['suffix']<=(b+7)//8+6,'rounding')
    print('PASS 7 full indices, 319590 independent rows, both directions, 13929 prior sums checked')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,required=True,help='path to the compiled cells.cpp')
    p.add_argument('--zip',type=Path,help='original EF supplement')
    p.add_argument('--data',type=Path,help='read the J9 files, then re-encode')
    out=p.add_mutually_exclusive_group()
    out.add_argument('--pack',type=Path,help='new directory for J9')
    out.add_argument('--restore',type=Path,help='new directory for V3')
    opt=p.parse_args()
    run(opt.native,opt.zip,opt.data,opt.pack,opt.restore)

