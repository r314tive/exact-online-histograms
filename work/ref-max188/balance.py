"""Repair the X1,D1,Y1 zero-input residuals of the alternate kernel.
This changes only three labels, transfers zero history mass, and restores Lp."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('replay.py'))).items()if not k.startswith('__')})
d=Path(__file__).resolve().parent
def repair():
    doc,axis=load(d/'altbase.json.gz')
    positions={tuple(line[:4]):line for line in axis}
    for l,m,sgn in [(166,288,-1),(169,540,1),(170,140,1)]:
        row=doc['layers'][2][l]['read'][0]
        for word,sign in [('00023',sgn),('00024',-sgn)]:
            k=Y.index(word)
            ix=(1,l,0,k)
            val=Q(6*sign,m)
            row[str(k)]=str(Q(row.get(str(k),'0'))+val/4)
            ar=positions.setdefault(ix,[*ix,*['0']*8])
            for i in range(4):ar[4+i]=str(Q(ar[4+i])+val*((i==0)-Q(1,4)))
    ar=[line for _,line in sorted(positions.items()) if any(Q(v)for v in line[4:])]
    raw=json.dumps([doc,ar],sort_keys=True,separators=(',',':')).encode()
    file=d/'balanced.json.gz'
    if not file.exists():file.write_bytes(gzip.compress(raw,mtime=0))
    assert gzip.decompress(file.read_bytes())==raw
    return file
def pslopes(layers):
    values={}
    for l,(out,_) in enumerate(layers[2]):
        dmax=max(sum(abs(dot(a,p,1)-dot(a,pp,1)) for a in merged(out[0],out[c0+1]).values())*Q(1,2)for p,pp in combinations(range(1,5),2)for c0 in range(5))
        if dmax:values[l]=dmax
    return values
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    alt=affine_document(d/'altbase.json.gz')
    unbalanced=pslopes(alt)
    print('control at 170',unbalanced[170])
    assert unbalanced[170]==Q(6,35)
    k=affine_document(repair())
    replay(k,mass=324)
    active=pslopes(k)
    for l,val in active.items():print(l,val)
    assert len(active)==14 and max(active.values())==active[170]==Q(1,7)
    assert active[168]==Q(7,270) and all(l not in active for l in [167,172,173,177,178,182,183])
    print('PASS CPU seconds',time.process_time())
