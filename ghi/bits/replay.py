"""Verify the finite corpus and cross-frame integer transport, offline.

This script accepts the seven pinned inputs only. It never writes to the
source. Optional outputs require a new directory. No dependency installation.
"""
from pathlib import Path
from collections import Counter
import argparse,contextlib,hashlib,io,json,sys,zipfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import shared as R4
from shared import need,digest,dv,PIN
import binary as B5
import conditional as C6
import packing
FULL=HERE.parent/'EF/upload/private-weights-lean.zip'
M=HERE/'manifest.json'
need(digest(M.read_bytes())=='ea8b96aae46e5b915b183e6e2b03e7cfe88bcd4cb1ada2c8119110f6015fca6e','manifest')
EXPECTED=json.loads(M.read_bytes())
CM=HERE/'conditional.json'
need(digest(CM.read_bytes())=='20cd65810d2864db201198d67cb86c001c87a15958af284a0a733819d516645c','conditional roster')
for k,entry in json.loads(CM.read_bytes()).items():EXPECTED[k]['c6']=entry
need(all(set(x)=={'r4','b5','c6'} for x in EXPECTED.values()),'schema')
ORDER=tuple(sorted(PIN,key=lambda k:PIN[k]['packed'][0]))
need(set(ORDER)==set(EXPECTED)==set(dv.CASES),'case inventory')
EF_SHA='85f66e3e25d60d1b2b7026c3778345ad1e42c5daebd85fdaef629ce6b827ff9b'


def validate(k,kind,buf,stats=None):
    info=PIN[k]['packed'] if kind=='v3' else EXPECTED[k][kind]['file']
    need([len(buf),digest(buf)]==info,k,kind,'file mismatch')
    if stats is not None:need(stats==EXPECTED[k][kind]['counts'],k,kind,'counter mismatch')
    return buf


def load_c6(directory,k):
    src=directory/(k+'.d15c6')
    need(src.is_file() and src.stat().st_size==EXPECTED[k]['c6']['file'][0],'C6 size',k)
    return validate(k,'c6',src.read_bytes())


def save(directory,k,kind,data):
    if directory is not None:
        p=directory/(k+'.d15'+kind)
        with p.open('xb') as f:f.write(data)
        need(p.read_bytes()==data,'written bytes',k)


def line(k,mode,stats):
    return mode+' '+k+' '+json.dumps(dict(stats),sort_keys=True,separators=(',',':'))


@contextlib.contextmanager
def archive(path):
    if path is None:
        yield None
    else:
        with path.open('rb') as f:
            need(hashlib.file_digest(f,'sha256').hexdigest()==EF_SHA,'published ZIP')
            with zipfile.ZipFile(f) as z:
                for key in ('d15v3.py','transport.json'):
                    need(z.read('codec/'+key)==(HERE/key).read_bytes(),'codec',key)
                yield z


def unchanged(k,raw,new,kind,suffix):
    src=io.BytesIO(raw)
    dst=io.BytesIO(new)
    a=dv.header(src,dv.V3)
    b=dv.header(dst,kind)
    need(a==b and a[0]==k,'outer header')
    for _ in range(PIN[k]['frames']):
        n,x=dv.read_frame(src)
        m,y=dv.read_frame(dst)
        need(n*m>0 and len(str(n))==len(str(m)),'sign or length header width')
        tail=dv.inflate(x[1:],True)[1]
        head=len(x)-len(tail)
        need(x[:head]==y[:head],'modified XZ prefix')
    need(src.read()==b'0\n' and dst.read(2)==b'0\n' and len(dst.read())==suffix,'terminator')


def run(k,z,args):
    v3=validate(k,'v3',z.read('codec/data/'+k+'.d15v3')) if z else None
    if args.data:c6=load_c6(args.data,k)
    else:
        c6,enc=C6.convert(v3,k,True)
        validate(k,'c6',c6,enc)
    raw,dec=C6.convert(c6,k,False)
    validate(k,'c6',c6,dec)
    validate(k,'v3',raw)
    if v3 is not None:need(raw==v3,'V3 round trip',k)
    if args.data:
        second,enc=C6.convert(raw,k,True)
        need(second==c6,'C6 round trip',k)
    need(enc==dec,'C6 counters',k)
    unchanged(k,raw,c6,C6.MAGIC,dec['suffix'])
    if args.deep:
        r4,start=R4.convert(raw,k,True)
        validate(k,'r4',r4,start)
        prev,back=R4.convert(r4,k,False)
        need(prev==raw and start==back,'R4 round trip',k)
        unchanged(k,raw,r4,R4.MAGIC,0)
        print(line(k,'R4',back))
        b5,first=B5.convert(raw,k,True)
        validate(k,'b5',b5,first)
        other,last=B5.convert(b5,k,False)
        need(other==raw and first==last,'B5 round trip',k)
        unchanged(k,raw,b5,B5.MAGIC,0)
        print(line(k,'B5',last))
        C=packing.inspect(k,raw)
        need(C['whole']==back.get('bits',0) and C['prior']==back.get('prior',0)
            and C['interior']==C['prior']+C['rows'],'whole rows',k)
        for key in ('bits','whole','double','rows'):
            need(C[key]==last.get(key,0),'bit counts',key,k)
        for key in ('rows','improved','individual','raw','suffix'):
            need(C[key]==dec.get(key,0),'pair lengths',key,k)
        for a,b in [('dummy','single'),('groups','blocks'),('bits','fixed'),
                    ('bits','uniform'),('prior','old')]:
            need(C[a]==dec.get(b,0),'counts',a,b,k)
        print(line(k,'LIMIT',C))
    else:C=Counter()
    save(args.pack,k,'c6',c6)
    save(args.restore,k,'v3',raw)
    print(line(k,'C6',dec))
    print('MATCH',k,len(raw),len(c6),digest(c6),digest(raw),flush=True)
    return C


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zip',type=Path,help='published EF ZIP to encode or compare with')
    parser.add_argument('--data',type=Path,help='directory of seven existing C6 files')
    parser.add_argument('--deep',action='store_true',help='check R4, B5, intervals, masks and coding limits')
    outputs=parser.add_mutually_exclusive_group()
    outputs.add_argument('--pack',type=Path,help='new directory for C6')
    outputs.add_argument('--restore',type=Path,help='new directory for V3')
    args=parser.parse_args()
    if args.data is None and args.zip is None and (HERE/'data').is_dir():
        args.data=HERE/'data'
    if args.data is None and args.zip is None:args.zip=FULL
    if args.zip and not args.zip.is_file():
        parser.error('provide --zip path/to/private-weights-lean.zip or --data folder/of/C6')
    total=Counter()
    with archive(args.zip) as z:
        if args.data:
            for k in ORDER:load_c6(args.data,k)
        for p in (args.pack,args.restore):
            if p is not None:p.mkdir()
        for k in ORDER:
            total.update(run(k,z,args))
    if args.deep:
        print(line('TOTAL','LIMIT',total))
        need(total['whole']==13004473 and total['bits']==13021546 and total['prior']==13929
             and total['pairs']==224975257 and total['rows']==305661
             and total['interior']==319590 and total['variable']==10890340,'census')
        need(total['example']==1 and total['improved']==79478 and total['dummy']==18
             and total['groups']==1197 and total['suffix']==1562217
             and total['var']==13090520 and total['extra0']==238364,'conditional results')
    sizes=[sum(PIN[k]['packed'][0] for k in ORDER)]
    sizes.extend(sum(EXPECTED[k][j]['file'][0] for k in ORDER) for j in ('r4','b5','c6'))
    need(sizes==[74624644,72999086,72996953,72971589],'sizes')
    print('PASS 7 V3 / C6 witnesses',sizes[0],sizes[3],'bytes saved',sizes[0]-sizes[3])
    if args.deep:print('PASS R4',sizes[1],'B5',sizes[2],'bytes and 319590 interior rows')


if __name__=='__main__':main()
