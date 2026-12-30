"""One exact replacement for cap, with 20 units movable on V24.
No optimization or imports of model code. Use from U at nice 15."""
from fractions import Fraction as Q
from collections import Counter
import os,sys,runpy,json,gzip,time,hashlib,platform
from itertools import combinations_with_replacement
from pathlib import Path
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
A=range(5)
Y=[''.join(t)for t in combinations_with_replacement('01234',5)]
def out(x,c):
    return str(Y.index(''.join(sorted(x+str(c)))))
def add(row,key,x):
    val=Q(row.get(key,0))+x
    assert 0<=val<=1,(key,x,val)
    if val:row[key]=str(val)
    else:row.pop(key,None)
# Rows s of read-zero at step seven, (label, delta probability).
delta={
  22 : {126: '-7/270', 134: '7/270'} ,
  23 : {126: '-14/135', 129: '7/90', 134: '7/270'} ,
  28 : {126: '7/270', 128: '-7/270'} ,
  29 : {21: '-14/135', 126: '14/135'} ,
  30 : {21: '14/135', 128: '-14/135'} ,
  35 : {127: '-7/270', 128: '7/270'} ,
  37 : {23: '-14/135', 128: '14/135'} ,
  38 : {23: '14/135', 127: '-14/135'} ,
  60 : {127: '-1/378', 129: '1/144', 134: '-13/3024'} ,
  61 : {127: '4/1107', 134: '-4/1107'} ,
  62 : {21: '-1/108', 128: '1/108'} ,
  65 : {127: '1/108', 128: '-1/108'} ,
  69 : {126: '1/108', 134: '-1/108'} ,
  71 : {21: '1/108', 126: '-1/108'} ,
  73 : {126: '1/108', 129: '-1/108'} ,
  74 : {129: '14/1107', 134: '-14/1107'} ,
  76 : {126: '-1/108', 128: '1/108'} ,
  79 : {23: '-1/108', 127: '1/108'} ,
  81 : {23: '1/108', 128: '-1/108'} ,
  108 : {129: '-7/90', 134: '7/90'} ,
  119 : {21: '1/324', 127: '-5/2268', 129: '-1/432', 134: '13/9072'} ,
  129 : {21: '-1/324', 134: '1/324'} ,
  132 : {23: '1/324', 126: '-1/324', 127: '-1/324', 129: '1/324'} ,
  141 : {23: '-1/324', 126: '1/324'} ,
}
edits={
    172: {'0013':7, '00013':-7},
    173: {'0013':7, '0014':-14, '00013':7},
    178: {'0012':-14, '0014':14},
    182: {'0123':-7, '00013':7},
    183: {'0012':14, '0023':-7, '00013':-7},
}
def transform(doc):
    _,T,labels=doc['layers']
    for s,change in delta.items():
        row=T[s]['next_read'][0]
        assert not sum(map(Q,change.values()))
        for l,v in change.items():add(row,str(l),Q(v))
    for l,row in edits.items():
        den=324 if l in (172,182) else 540
        assert not sum(row.values())
        for x,mass in row.items():
            f=Q(mass,den)
            if len(x)==5:add(labels[l]['skip'],str(Y.index(x)),f)
            else:
                for c in A:add(labels[l]['read'][c],out(x,c),f)
    return doc
def seed():
    raw=(u/'confined188/cap.json.gz').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702'
    doc,axes=json.loads(gzip.decompress(raw))
    return transform(doc),axes
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    print('seed.py sha256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    obj=seed()
    print('edited T-rows',len(delta),'entries',sum(map(len,delta.values())))
    data=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    file=wd/'seed20.json.gz'
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('uncompressed sha256',hashlib.sha256(data).hexdigest())
    verify=u/'confined188/independent.py'
    print('confined188/independent.py sha256',hashlib.sha256(verify.read_bytes()).hexdigest())
    runpy.run_path(str(verify))['check'](file,Q(14))
