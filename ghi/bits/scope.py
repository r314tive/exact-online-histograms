"""Small independent checks for three boundary conditions of the note."""
from pathlib import Path
from collections import Counter
import argparse,io,itertools,math,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import cells as C
from shared import dv,need,PIN,records,digest
from replay import archive,FULL


def examples(raw):
    # This fractional width tests a single index but would claim two choices.
    counts=Counter(l+u+4*v for l,u,v in itertools.product((0,4),range(4),(0,2)))
    need(counts==Counter(range(16)) and (11-4)//4==1,'fractional window')
    print('REJECT fractional window 3/2 at Q=4 with high support 0,2')
    need([len(raw),digest(raw)]==PIN['50000']['packed'],'case')
    f=io.BytesIO(raw)
    k,r,_=dv.header(f,dv.V3)
    sign,body=dv.read_frame(f)
    need(sign>0 and f.read()==b'0\n' and k=='50000','frame')
    entries=list(records(dv.fields(dv.inflate(body[1:],True)[0])))
    c=bytes(map(int,k))
    part=0;forced=0;empty=0;direct=0
    for i,(tag,g,h,m,a) in enumerate(entries):
        if tag==1:
            if len(h) and h[-1]==5 and sum(g)==7 and 5 not in h[:-1]:
                forced+=1
                z=[c[j]+g[j]+h[:-1].count(j) for j in range(5)]
                empty+=int(0 in z)
                # Enumerate all histograms of samples using the new position.
                # Count compatible selections of the other four positions.
                def choose(n,t):
                    if any(t[j]>n[j] or t[j]<0 for j in range(5)):return 0
                    return math.prod(math.comb(n[j],t[j]) for j in range(5))
                common=sum(min(choose(z,[x[j]-int(a==j) for j in range(5)])
                               for a in range(5)) for x in dv.ANSWER)
                need(common==math.prod(sorted(z)[:4]),'common contribution')
                if part==368:need(z==[5,0,0,0,7] and common==0,'zero example')
            part+=1
        if tag==4 and not a&1 and (m>>65)&31:
            direct+=1
            if i==3071:need((tuple(g),h,m>>65,a)==((0,0,1,1,1),b'',2114,0),'direct example')
    need((part,forced,empty,direct)==(2065,171,132,960),'counts')
    print('PASS 50000 four-letter product for 171 forced rows incl 132 zero contributions')
    print('PASS 960 direct contributions to read zero without the reusable-group action bit')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native',type=Path,help='decoder when using J9 data')
    p.add_argument('--zip',type=Path)
    opt=p.parse_args()
    if (HERE/'j9').is_dir() and opt.zip is None:
        if opt.native is None:p.error('supply --native or --zip')
        examples(C.convert((HERE/'j9/50000.d15j9').read_bytes(),'50000',opt.native,False)[0])
    else:
        with archive(opt.zip or FULL) as z:examples(z.read('codec/data/50000.d15v3'))

