"""Verify the orbit format directly against the original JSON, with optional stdout."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import mixed as m
import d15v3 as transport
from mixed import need, base, indexes, HEADER, WIDTH, LITERAL, PARTIAL, FORCED, ORBIT
import argparse, gzip, hashlib, json, lzma, resource, time
def fields(payload):
    lengths=HEADER.unpack_from(payload)
    pos=HEADER.size
    need(sum(lengths)+pos==len(payload),'unexpected payload size')
    for n in lengths:
        yield payload[pos:pos+n]
        pos+=n
def stream(payload,R,c,archive,partial_only,contains_partial):
    lit,gp,tags,arcs,dist,cp,cf,cr,ct,high,low=fields(payload)
    need(len(high)==len(low) and len(high)%8==0,'bad weight length')
    need(not cr and 3 not in tags,'noncanonical tag 3')
    need((PARTIAL in tags)==contains_partial,'partial frame flag')
    it=iter(lit.splitlines())
    def unpackmask(raw,width):
        bs=m.unplanes(raw,width)
        for j in range(0,len(bs),width):
            yield int.from_bytes(bs[j:j+width],'little')
    masks={i:unpackmask(raw,WIDTH[i]) for i,raw in ((1,cp),(2,cf),(4,ct))}
    actions=iter(arcs)
    fresh=base.weights(high+low,R,False)
    offsets=base.integers(dist)
    history=[]
    where=0
    def pop():
        d=next(offsets)
        need(d<=len(history),'invalid weight index')
        v=history[-d] if d else next(fresh)
        need(v>0,'nonpositive weight')
        history.append(v)
        return v
    for tag in tags:
        if tag==LITERAL:
            k=next(it);v=pop()
            need(k.startswith(b'[[') and not k.startswith(m.XSTART),'bad literal')
            if not partial_only:yield k,v
            continue
        need(tag in masks,'bad tag')
        g=gp[where:where+5]
        length=gp[where+5]
        h=gp[where+6:where+6+length]
        where+=6+length
        need(len(h)==length and length<=4 and max(h,default=0)<=5 and sum(g)<=7,'bad retained context')
        bits=next(masks[tag])
        if tag==PARTIAL or tag==FORCED:
            need(0<bits<1<<126,'bad answer mask')
            if partial_only and tag==FORCED:continue
            for i in indexes(bits):
                v=0 if tag==FORCED else next(fresh)
                need(tag==FORCED or v>0,'nonpositive partial')
                yield m.key(g,h,5,m.ANSWER[i]),v
            continue
        acts=next(actions);seed=bits&((1<<65)-1)
        need(acts<64 and bits<1<<90,'bad orbit record')
        # A skipped frame may introduce a seed referenced in this frame.
        # The first pass only needs frame-local distances and partial skips.
        # The full pass checks every inter-frame reference in stream order.
        if partial_only:
            need(not (acts&32 and seed),'unexpected stored orbit')
            for _ in range(bits.bit_count()):pop()
            continue
        t=(g,h)
        if acts&32:
            need(t in archive and not seed,'uninitialized orbit')
            seed,weights=archive[t]
        else:
            weights=[pop() for _ in range(seed.bit_count())]
            if seed:
                need(t not in archive,'duplicate orbit seed')
                archive[t]=(seed,weights)
        singles=[(*m.FIVE[j],pop()) for j in indexes(bits>>65)]
        need(bool(seed)==bool(acts&31) and (seed or singles),'empty orbit')
        val=dict(zip(indexes(seed),weights,strict=True))
        tab=m.table(m.group(c,g,h))
        gen=list(m.tied(tab,acts&31,val))
        need(sum(1<<j for j in {a for a,y,w in gen})==(acts&31),'illegal action')
        need(set(tab[0][a,y] for a,y,w in gen)==val.keys(),'lost orbit member')
        for a,y,w in sorted(gen+singles):yield m.key(g,h,a,y),w
    need(where==len(gp),'group overflow')
    for it2 in (it,actions,offsets,fresh,*masks.values()):
        need(next(it2,None) is None,'unconsumed column')
def frames(f,R,c,partial_only,outer=False):
    archive={}
    while n:=int(f.readline()):
        need(abs(n)<=100_000_000,'huge frame')
        if partial_only and n<0:
            f.seek(-n,1)
            continue
        blob=f.read(abs(n))
        need(len(blob)==abs(n),'truncated frame')
        if outer:
            payload=transport.expand_frame(''.join(map(str,c)),R,blob)
        else:
            payload=transport.inflate(blob)[0]
        yield from stream(payload,R,c,archive,partial_only,n>0)
    need(not f.read(1),'trailing bytes')
def decode(f,case,stats):
    magic=f.readline()
    need(magic in (transport.Q2,transport.V3) and f.readline()==case.encode()+b'\n','header')
    outer=magic==transport.V3
    R=int(f.readline());c=bytes(map(int,case))
    need(R==m.META[m.NAMES[case]]['scale'],'scale')
    rem=base.Residual(case,R)
    start=f.tell()
    for k,w in frames(f,R,c,True,outer):
        rem.add(k,w)
    f.seek(start)
    buf=bytearray(b'[')
    n=0
    for k,w in frames(f,R,c,False,outer):
        if not w:w=rem.recover(k)
        need(0<w<=rem.unit,'out-of-range mass')
        if n:buf.append(44)
        n+=1
        buf.extend(k+b'],"'+base.canonical(w,rem.den)+b'"]')
        if len(buf)>=1<<20:
            yield buf
            buf=bytearray()
    buf.append(93);yield buf
    stats.update(records=n,derived=rem.count)
def check(path,case,orig=None,output=False):
    key=m.NAMES[case]
    ref=m.META[key]
    size=0;h=hashlib.sha256();stats={}
    with path.open('rb') as f:
        stats['packed']=[path.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest()]
        pinned=json.loads((m.HERE/'verified.json').read_text(encoding='ascii'))[case]
        need(stats['packed']==pinned['packed'],'compressed file differs from the reference')
        f.seek(0)
        for chunk in decode(f,case,stats):
            size+=len(chunk)
            h.update(chunk)
            if orig:need(orig.read(len(chunk))==chunk,'canonical byte difference')
            if output:sys.stdout.buffer.write(chunk)
    if orig:need(not orig.read(1),'trailing source')
    stats.update(raw=[size,h.hexdigest()])
    for k in ('raw','records','derived'):
        need(stats[k]==ref[k],f'{case} {k} changed')
    need(stats==pinned,'wrong decoded content')
    return stats
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--compare',type=Path,metavar='ORIGINAL_GZIP_DIRECTORY')
    args.add_argument('--stdout',action='store_true')
    args.add_argument('--save',type=Path)
    args.add_argument('cases',nargs='*')
    opts=args.parse_args()
    need(all(c in m.NAMES for c in opts.cases),'unknown case')
    if opts.stdout:need(len(opts.cases)==1,'choose one case')
    results={}
    for case in opts.cases or sorted(m.NAMES):
        t=time.monotonic();path=m.HERE/'data'/f'{case}.d15v3'
        if opts.compare:
            source=opts.compare/m.NAMES[case].replace('.d15f','.json.gz')
            with gzip.open(source,'rb') as r:stats=check(path,case,r,opts.stdout)
        else:stats=check(path,case,None,opts.stdout)
        results[case]=stats
        print('PASS',case,'literal' if opts.compare else 'digest',stats,round(time.monotonic()-t,2),'rss',resource.getrusage(0).ru_maxrss,file=sys.stderr,flush=True)
    if opts.save:
        with opts.save.open('x') as out:json.dump(results,out,indent=2,sort_keys=True);out.write('\n')

