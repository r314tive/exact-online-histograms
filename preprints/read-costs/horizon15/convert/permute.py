"""Materialize permutations and the representative successor frames."""
import gzip
import gc
import hashlib
from pathlib import Path
import resource
import sys
import time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from sparse import Graph, CASES, A, index, need, depth

def move(s,p,inv):
    x,h=s
    if type(x) is int:
        return x,bytes(h[j] for j in inv)
    if x is None:
        return None,h.translate(p)
    return bytes(x[j] for j in inv),h.translate(p)

def permutations(g,pid,xid):
    yield [len(g.group),len(pid),len(xid)]
    for p,inv in g.group:
        pp=[pid[move(s,p,inv)] for s in pid]
        xx=[xid[move(s,p,inv)] for s in xid]
        need(len(set(pp))==len(pid) and len(set(xx))==len(xid),'action not bijective')
        yield [*p[:5],*pp,*xx]

def frames(g,xid,rid,gid):
    yield [len(g.group),len(rid)]
    for r in rid:
        row=[xid[r]]
        for a in A:
            y=g.next(r,a) if depth(g,r)<9 else r
            child,p=g.concrete[y]
            need(move(y,*g.group[gid[p]])==child,'wrong action')
            if y==r:
                need(child==r and gid[p]==0,'identity')
            row.extend([rid[child],gid[p]])
        yield row

def write(path,rows):
    temp=path.with_suffix('.part')
    raw=hashlib.sha256()
    with temp.open('xb') as sink,gzip.GzipFile(filename='',fileobj=sink,mode='wb',mtime=0,compresslevel=2) as f:
        for row in rows:
            z=(' '.join(map(str,row))+'\n').encode()
            raw.update(z)
            f.write(z)
    with gzip.open(temp,'rb') as f:
        need(hashlib.file_digest(f,'sha256').digest()==raw.digest(),'gzip verification')
    if path.exists():
        with gzip.open(path,'rb') as f:
            need(hashlib.file_digest(f,'sha256').digest()==raw.digest(),'changed data')
        temp.unlink()
    else:
        temp.rename(path)
    with path.open('rb') as f:
        print(path.name,path.stat().st_size,'sha256',hashlib.file_digest(f,'sha256').hexdigest(),
              'rawSHA256',raw.hexdigest(),flush=True)

def export(code):
    tic=time.monotonic()
    g=Graph(code)
    pid,xid=index(g)
    rid={s:i for i,s in enumerate(s for s in xid if s in g.representatives)}
    gid={p:i for i,(p,inv) in enumerate(g.group)}
    need(next(iter(gid))[:5]==bytes(A) and list(gid)==sorted(gid),'group ordering')
    need(rid[g.root]==0 and len(rid)==len(g.order),'representatives')
    write(ROOT/(code+'.frame.gz'),frames(g,xid,rid,gid))
    write(ROOT/(code+'.perm.gz'),permutations(g,pid,xid))
    print('PASS',code,len(gid),len(pid),len(xid),len(rid),'seconds',round(time.monotonic()-tic,2),
          'ru_maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

