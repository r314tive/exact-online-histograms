"""Cross the two conditional counts row by row. One row can straddle
a rounding threshold. Its fallback must agree as an exact integer.
Neither a checksum of ranks nor a sum of lengths alone is sufficient.
"""
from pathlib import Path
import io,sys,argparse,hashlib,subprocess
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cells as C
import enclose as E
from shared import dv,need,PIN,digest
from testcells import number
from replay import ORDER,archive,FULL,line


def checkcase(raw,k,exact,bounds):
    keys=[]
    data,where,old=E.emit(k,raw,keys)
    need(len(keys)==len(set(keys))==len(where),'context count')
    cmd=subprocess.run([str(bounds.resolve())],input=data,capture_output=True,check=True)
    box=cmd.stdout.splitlines()
    need(len(box)==len(keys) and not cmd.stderr,'bounds')
    f=io.BytesIO(raw)
    case,r,_=dv.header(f,dv.V3)
    need(case==k and [len(raw),digest(raw)]==PIN[k]['packed'],'V3')
    book=C.Joint(case,r)
    while True:
        n,blob=dv.read_frame(f)
        if not n:break
        book.frame(blob,n>0,True)
    packet=book.packet(True)
    order=sorted(range(len(keys)),key=lambda i:len(keys[i]))
    need(not f.read(1) and sorted(book.pending,key=len)==[keys[i] for i in order],'context order')
    result=io.BytesIO(C.native(exact,'test',packet))
    P=io.BytesIO(packet)
    need(number_rows(P)==len(keys),'group count')
    parts=Counter()
    evidence=hashlib.sha256()
    for i in order:
        at=where[i]
        n,prior,target=C.ROW.unpack(P.read(C.ROW.size))
        need(n==data[at] and prior==old[i] and E.N.unpack_from(data,at+1)[0]==target,'shape')
        occupied=0
        for j in range(n):
            a,d,x=C.ITEM.unpack(P.read(C.ITEM.size))
            need((d,a)==tuple(data[at+9+2*j:at+11+2*j]),'field')
            occupied|=((1<<d)-1)*(a&-a)
        if not prior:
            starts=occupied&~(occupied<<1)&~(occupied<<2)
            parts['components']+=starts.bit_count()
            need(starts.bit_count()>=1,'empty free row')
        count,rank=number(result),number(result)
        lo,hi,s=map(int,box[i].split())
        need(0<=rank<count and 0<=lo<=hi and 0<=s and lo<<s<=count<=hi<<s,'bad interval',k,i)
        if not lo or (lo-1).bit_length()!=(hi-1).bit_length():
            need(E.exact(data,at)==count,'independent exact fallback',k,i)
            parts['exact']+=1
        else:need(s+(hi-1).bit_length()==(count-1).bit_length(),'wrong bit count',k,i)
        parts['prior' if prior else 'free']+=1
        parts['fixedPrior' if prior else 'fixedFree']+=(count-1).bit_length()
        evidence.update(bytes([len(keys[i])])+keys[i])
        for a in (count,rank,lo,hi,s):
            w=(a.bit_length()+7)//8
            evidence.update(w.to_bytes(4,'little')+a.to_bytes(w,'little'))
    head=C.CARDS.unpack(result.read(C.CARDS.size))
    prod=C.nat(result)
    need(list(head[:4])==[parts[v] for v in ('free','prior','fixedFree','fixedPrior')],'case totals')
    need(head[4]==(int.from_bytes(prod,'little')-1).bit_length(),'product bit length')
    need(len(result.read())==(head[4]+7)//8 and not P.read(1),'end of packet')
    print(line(k,'PAIRED',parts),digest(prod),evidence.hexdigest(),flush=True)
    return parts

def number_rows(P):
    return C.U.unpack(P.read(C.U.size))[0]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,required=True)
    p.add_argument('--bounds',type=Path,required=True)
    p.add_argument('--zip',type=Path,default=FULL)
    a=p.parse_args()
    total=Counter()
    with archive(a.zip) as z:
        for k in ORDER:total.update(checkcase(z.read('codec/data/'+k+'.d15v3'),k,a.native,a.bounds))
    print(line('TOTAL','PAIRED',total))
    need(total['free']==305661 and total['prior']==13929 and total['exact']==23535,'totals')
    print('PASS 319590 labelled intervals, ranks and row shapes incl 23535 exact fallbacks')

