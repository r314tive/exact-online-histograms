"""Lossless cross-frame coding of the seven existing D15V3 witnesses.

Only the external mantissas change. No recompression of the XZ prefix.
The admissible inputs are the seven hash-pinned finite witnesses, not
arbitrary arrays. This script checks integer storage, not a policy theorem.
"""
from pathlib import Path
from array import array
from bisect import bisect_left
from collections import Counter
import argparse,functools,hashlib,io,json,sys,zipfile

HERE=Path(__file__).resolve().parent
def need(test,*args):
    if not test:raise ValueError(args)
def digest(b):
    return hashlib.sha256(b).hexdigest()

need(sys.version_info>=(3,11) and __debug__,'Use CPython 3.11+ without -O')
need(digest((HERE/'d15v3.py').read_bytes())=='85100748e62c60e46eef52816f84f1e031311ead00380e2576324cf46603c932','decoder identity')
need(digest((HERE/'transport.json').read_bytes())=='319383754a97e2fa76d1b62f5d99923b78bd676cc0d1cfa9ffe457b5be214ae4','V3 roster')
sys.path.insert(0,str(HERE))
import d15v3 as dv
PIN=json.loads((HERE/'transport.json').read_bytes())
MAGIC=b'D15R4\n'

@functools.lru_cache(maxsize=50000)
def multiplicities(blocks,mask,seed):
    labels=dv.SQUARE if seed else dv.ANSWER
    return bytes(dv.mult(labels[i],blocks) for i in dv.bits(mask))

def coeff(c,g,h,mask,seed=False):
    return multiplicities(tuple(tuple(t) for t in dv.blocks(c,g,h)),mask,seed)

def slot(lengths,old):
    # Never erase a second mass from an equation used by an earlier layer.
    if old:return None
    j=max(range(len(lengths)),key=lengths.__getitem__)
    return j if lengths[j]>1 else None

def records(cols):
    groups,tags,arcs=cols[1:4]
    off=0
    actions=iter(arcs)
    p,f,t=dv.mask_iter(cols[5],16),dv.mask_iter(cols[6],16),dv.mask_iter(cols[8],12)
    for tag in tags:
        if tag==0:
            yield tag,None,None,0,0
            continue
        need(off+6<=len(groups),'group')
        g=groups[off:off+5];n=groups[off+5];h=groups[off+6:off+6+n];off+=6+n
        need(len(h)==n and n<=4,'history length')
        if tag==4:
            yield tag,g,h,next(t),next(actions)
        else:
            need(tag in (1,2),'tag')
            yield tag,g,h,next(p) if tag==1 else next(f),0
    need(off==len(groups) and all(next(x,None) is None for x in (actions,p,f,t)),'group end')

def partition(s,cols):
    # The V3 scheduler indexes PARTIAL only in mixed frames. Complete
    # its inventory for frames without ORBIT, including literal positions.
    if cols[8]:
        need(len(s.parts)==cols[2].count(1),'mixed roster')
        return s.parts
    if not cols[5]:return {}
    ds=dv.ints(cols[4])
    fresh=0;rows={}
    for tag,g,h,mask,_ in records(cols):
        if tag==0:fresh+=int(not next(ds))
        elif tag==1:
            key=g+h
            need(key not in rows and 0<mask<1<<126,'partial support')
            factors=coeff(s.c,g,h,mask)
            rows[key]=fresh,factors
            fresh+=len(factors)
        else:need(tag==2,'unexpected row')
    need(fresh==s.fresh and next(ds,None) is None,'unmapped slots')
    return rows

def analyze(s,cols):
    # The schedule is a pure function of the frozen XZ prefix.
    rows=partition(s,cols)
    rules=list(s.equations())
    rejected,cs=dv.controls(cols[7],len(rules),s)
    need(not cs or len(cs)==len(rows),'selector size')
    commands=[]
    omitted=set()
    for j,(kind,i,row,constant) in enumerate(rules):
        if j in rejected:continue
        need(i not in omitted and row.get(i),'pivot')
        commands.append((i,row,constant))
        omitted.add(i)
    for (start,factors),sel in zip(rows.values(),cs):
        if sel:
            i=start+sel-1
            need(i not in omitted and sel<=len(factors),'partial target')
            omitted.add(i)
    before=sorted(omitted)
    lengths=cols[9]
    need(len(lengths)+len(before)==s.fresh and max(lengths,default=0)<=64,'numeric columns')
    holes={}
    work=[]
    for j,(key,(start,co)) in enumerate(rows.items()):
        stop=start+len(co)
        old=cs[j] if cs else 0
        first=bisect_left(before,start)
        need(bisect_left(before,stop)==first+int(bool(old)),'unexpected earlier pivot')
        base=start-first
        if not old:need(base+len(co)<=len(lengths),'partial range')
        pick=slot(lengths[base:base+len(co)],old)
        if pick is not None:
            pos=base+pick
            need(pos not in holes and start+pick not in omitted,'repeated hole')
            holes[pos]=start+pick
        work.append((key,start,co,old,pick,base))
    return commands,omitted,holes,work

def solve(row_sum,other,coef,unit):
    need(coef>0,'nonpositive multiplicity')
    w,r=divmod(row_sum-other,coef)
    need(not r and 0<w<=unit,'partial divisibility or range')
    return w

def numbers(R,unit,count,commands,omitted,holes,cols,tail,writing,refill=None):
    lengths=bytearray(cols[9])
    if not writing:
        for i in holes:lengths[i]=0
    residues=dv.restore_residues(cols[10],len(lengths),R)
    if refill is None:q=array('Q',dv.unpack(lengths,tail))
    else:
        need(writing and not holes,'bad secondary layout')
        q=refill(lengths,tail)
    need(len(q)==len(lengths),'quotient count')
    result=[]
    cursor=0
    for i in range(count):
        if i in omitted:result.append(None)
        else:
            w=q[cursor]*R+residues[cursor]
            if cursor in holes and not writing:
                need(i==holes[cursor],'fresh slot lookup')
                w=None
            else:need(0<w<=unit,'stored weight')
            result.append(w)
            cursor+=1
    need(cursor==len(q),'consumption')
    for i,row,const in commands:
        need(result[i] is None,'invalid pivot')
        for k,m in row.items():
            if k!=i:
                need(result[k] is not None,'nonpartial depends on missing slot')
                const-=result[k]*m
        w,r=divmod(const,row[i])
        need(not r and 0<w<=unit,'local equation')
        result[i]=w
    return result,residues,q


class Ledger:
    """A distinct ledger is used for each of the seven initial histograms."""
    def __init__(self,k,r):
        self.case=k
        self.c=bytes(map(int,k))
        self.unit=r*72072*10**12
        self.R=r
        self.split=k in dv.SPLIT
        self.b=dv.BLOCK.get(k,5)
        self.seed={}
        self.read=Counter()
        self.pending={}
        self.incoming={}
        self.frames=[]
        self.details=Counter()

    def observe(self,s,cols,v):
        # Distances are frame-local. A seed archive, in contrast, is global.
        for key,j in s.incoming.items():
            need(key not in self.incoming and v[j] is not None,'duplicate or missing b')
            self.incoming[key]=v[j]
        if not cols[8]:return
        history=array('I')
        distances=dv.ints(cols[4])
        cursor=0
        def pop():
            nonlocal cursor
            d=next(distances)
            need(d<=len(history),'distance')
            if d:i=history[-d]
            else:i=cursor;cursor+=1
            history.append(i)
            need(v[i] is not None,'read depends on an erased partial weight')
            return v[i]
        for tag,g,h,mask,act in records(cols):
            if tag==0:pop();continue
            if tag==1:cursor+=mask.bit_count();continue
            if tag==2:continue
            key=g+h
            seed=mask&((1<<65)-1)
            if seed:
                need(not act&32 and key not in self.seed,'duplicate seed')
                self.seed[key]=sum(m*pop() for m in coeff(self.c,g,h,seed,True))
            if act&32:need(key in self.seed,'seed reference')
            if act&1:
                need((seed or act&32) and key in self.seed,'absent action-zero seed')
                self.read[key]+=self.seed[key]
            for j in dv.bits(mask>>65):
                a,missing=divmod(j,5)
                w=pop()
                if not a:
                    m=1 if not missing or missing in h else sum(
                        i not in h and self.c[i]==self.c[missing] and g[i]==g[missing]
                        for i in range(1,5))
                    need(m,'zero orbit coefficient')
                    self.read[key]+=m*w
        need(cursor==len(v) and next(distances,None) is None,'read cursor')

    def frame(self,body,positive,writing):
        need(body and body[0] in (0,1),'unsupported frame')
        data,tail=dv.inflate(body[1:],True)
        prefix=body[:len(body)-len(tail)]
        cols=dv.fields(data)
        del data
        need((1 in cols[2])==positive,'partial sign')
        if body[0]:cols[0]=dv.restore_lit(self.case,cols[0],cols[2].count(0))
        s=dv.Structure(self.case,self.R,cols)
        commands,omitted,holes,rows=analyze(s,cols)
        v,r,q=numbers(self.R,self.unit,s.fresh,commands,omitted,holes,cols,tail,writing)
        self.observe(s,cols,v)
        for key,start,co,old,pick,base in rows:
            need(key not in self.pending,'multiple PARTIAL groups for a context')
            need(key==dv.canonical(self.c,key[:5],key[5:]),'unrecognized frame of reference')
            z=old-1 if old else pick
            need(not old or pick is None,'second omission in a single equation')
            subtotal=sum(v[start+i]*m for i,m in enumerate(co) if i!=z)
            factor=co[z] if z is not None else None
            if old:
                self.details['prior']+=1
                target=None
            elif pick is None:
                self.details['kept']+=1
                target=None
            else:
                j=base+pick
                need(j in holes and holes[j]==start+pick,'wrong partial column')
                target=(len(self.frames),j,r[j],cols[9][j])
                self.details['new']+=1
                self.details['bits']+=cols[9][j]-1
            self.pending[key]=subtotal,factor,target
        self.frames.append((positive,prefix,cols[9],q))

    def entry(self,key,known):
        g,h=key[:5],key[5:]
        if len(h)==int(self.split):
            addr=key if self.split else (self.b,g)
            need(addr in self.incoming,'missing initial state')
            return self.incoming[addr],'initial'
        need(h,'unrecognized empty history')
        if h[-1]!=5:
            need(key[:-1] in self.read,'missing read predecessor')
            return self.read[key[:-1]],'read'
        if sum(g)<self.b or 5 in h[:-1]:
            need(key[:-1] in known,'missing skip predecessor')
            return known[key[:-1]],'skip'
        need(sum(g)==self.b,'invalid retained counts')
        total=dv.full_skip(self.c,g,h[:-1],self.unit)
        for b,n in dv.subcounts(g):
            for w in dv.subwords(h[:-1]):
                if b==g and w==h[:-1]:continue
                k=dv.canonical(self.c,b,w)
                need(k in known,'missing forced predecessor')
                total-=n*known[k]
        return total,'forced'

    def finish(self,writing):
        need(set(self.read)==set(self.pending),'unexpected read / partial support')
        known={}
        for key in sorted(self.pending,key=len):
            incoming,label=self.entry(key,known)
            amount=incoming-self.read[key]
            self.details[label]+=1
            need(0<amount<=incoming<=self.unit,'impossible row sum')
            subtotal,m,target=self.pending[key]
            if m is None:need(subtotal==amount,'fully specified row')
            else:
                w=solve(amount,subtotal,m,self.unit)
                if target is not None:
                    fi,pos,rem,n=target
                    q,r=divmod(w,self.R)
                    need(n==q.bit_length() and r==rem,'pivot length or remainder')
                    lst=self.frames[fi][3]
                    need(lst[pos]==(q if writing else 0),'inconsistent erased weight')
                    lst[pos]=0 if writing else q
            known[key]=amount
        need(self.details['prior']+self.details['new']+self.details['kept']==len(known),'row count')

    def produce(self,output,writing):
        for positive,prefix,full,quotients in self.frames:
            widths,tail=dv.mantissas(quotients)
            if writing:
                need(all(x==y or (not x and y>1) for x,y in zip(widths,full,strict=True)),'changed retained exponent')
            else:need(full==widths,'incorrect restored widths')
            size=len(prefix)+len(tail)
            output.write(dv.line(size if positive else -size))
            output.write(prefix)
            output.write(tail)
        output.write(b'0\n')

def convert(data,case,writing):
    f=io.BytesIO(data)
    k,r,header=dv.header(f,dv.V3 if writing else MAGIC)
    need(k==case and r==PIN[k]['scale'],'case or unit')
    out=io.BytesIO()
    out.write((MAGIC if writing else dv.V3)+header)
    book=Ledger(k,r)
    while True:
        n,body=dv.read_frame(f)
        if not n:break
        book.frame(body,n>0,writing)
    need(len(book.frames)==PIN[k]['frames'],'frame count')
    book.finish(writing)
    book.produce(out,writing)
    result=out.getvalue()
    a,b=(data,result) if writing else (result,data)
    need([len(a),digest(a)]==PIN[k]['packed'],'V3 identity')
    need(len(b)<=len(a),'no compression')
    return result,dict(book.details)

