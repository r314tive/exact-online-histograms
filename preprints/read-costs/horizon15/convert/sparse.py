"""Deterministic sparse expansion, once per concrete information state."""
import gc
import gzip
import hashlib
from pathlib import Path
import resource
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from graph import Graph, CASES, A, S, BYTE, flatten, need
from bind import Binding, active, ACTIONS, named_sources, Y

def depth(g,s):
    x,h=s
    return x if type(x) is int else len(h)+(0 if x is None else g.b)

def is_full(g,s):
    return s[0] is None and len(s[1])==g.b and S not in s[1]

def index(g):
    P = sorted((s for s in named_sources(g) if not is_full(g,s)),key=lambda s:depth(g,s))
    X = sorted(g.concrete,key=lambda s:depth(g,s))
    pid={s:i for i,s in enumerate(P)}
    xid={s:i for i,s in enumerate(X)}
    need(xid[g.root]==0 and len(pid)==len(P) and len(xid)==len(X), 'ids')
    return pid,xid

def bag(row,d):
    row.append(len(d))
    for k in sorted(d):
        row.extend((k,d[k]))

def push(row,d,pid):
    bag(row,{pid[s]:v for s,v in d.items() if v})

def p_line(g,b,pid,s):
    t = depth(g,s)
    scale,*totals = b.source[s]
    row=[t,scale]
    x,h=s
    need(scale>0,'nonpositive scale',s)
    m=0
    for a,total in zip(ACTIONS,totals):
        if type(x) is int:
            ans = b.early.get((s,a),{})
        else:
            q = b.Q.get((x,h+BYTE[a]))
            ans = {q[1][k]:v for k,v in q[0].items()} if q else {}
        if t==9:
            move={s:total} if total else {}
        elif type(x) is int or (x is None and t==g.b):
            move=b.moves.get((s,a),{})
        else:
            move={(x,h+BYTE[a]):total} if total else {}
        need(sum(ans.values())==sum(move.values())==total,'partial transfer',s,a)
        need(all(depth(g,d)==min(9,t+1) for d in move),'partial destination depth')
        bag(row,ans)
        push(row,move,pid)
        m+=len(ans)
    return row,m

def x_line(g,b,pid,xid,s):
    t=depth(g,s)
    x,h=s
    rep=g.concrete[s][0]
    row=[t,int(s==rep),*(a+b for a,b in zip(g.c,flatten(s)))]
    for a in A:
        nxt=g.next(s,a) if t<9 else s
        need(depth(g,nxt)==min(t+1,9),'true destination depth')
        row.append(xid[nxt])
    here=dict(active(s))
    need(sum(m*b.source[src][0] for src,m in here.items())<g.unit,'nonpositive full mass',s)
    push(row,here,pid)
    if t==9:
        gr={}
    elif type(x) is int or (x is None and t==g.b):
        gr=b.moves.get((s,S),{})
    else:
        dst=x,h+BYTE[S]
        v=b.paid.get(dst,0)
        gr={dst:v} if v else {}
    if t<9:
        expected = sum(g.c)+t
        from math import prod,comb
        n=row[2:7]
        skip=(g.unit//comb(expected+1,5))*(comb(expected,5)+prod(n)//max(n))
        partial=sum(m*b.source[src][1] for src,m in here.items())
        need(sum(gr.values())+partial==skip,'full skip',s)
    need(all(depth(g,d)==t+1 for d in gr),'grant destination depth')
    push(row,gr,pid)
    return row,len(here)

def emit(code):
    path=ROOT/(code+'.txt.gz')
    temp=ROOT/(code+'.part')
    tic=time.monotonic()
    g=Graph(code)
    b=Binding(g)
    print('BIND',code,dict(b.stats),flush=True)
    pid,xid=index(g)
    for s in pid:
        x,h=s
        if type(x) is int:
            mass=b.B.get(s,0)
            q=[sum(b.early.get((s,a),{}).values()) for a in ACTIONS]
        else:
            mass=(b.B if x is not None and len(h)==int(g.split) else b.paid).get(s,0)
            q=[b.paid.get((x,h+BYTE[a]),0) for a in ACTIONS]
        need(all(q[0]+v==mass for v in q[1:]),'partial balance',s)
        b.source[s]=[mass,*q]
    print('INDEX',code,len(pid),len(xid),flush=True)
    m=0
    pairs=0
    rawhash=hashlib.sha256()
    size=0
    def write(row):
        nonlocal size
        z=(' '.join(map(str,row))+'\n').encode('ascii')
        rawhash.update(z)
        size+=len(z)
        f.write(z)
    with temp.open('xb') as sink,gzip.GzipFile(filename='',fileobj=sink,mode='wb',mtime=0,compresslevel=2) as f:
        write([g.unit,len(pid),len(xid)])
        for s in pid:
            r,n=p_line(g,b,pid,s)
            write(r)
            m+=n
        for s in xid:
            r,n=x_line(g,b,pid,xid,s)
            write(r)
            pairs+=n
    with gzip.open(temp,'rb') as f:
        sha=hashlib.file_digest(f,'sha256').hexdigest()
    need(sha==rawhash.hexdigest(),'gzip verification')
    if path.exists():
        with gzip.open(path,'rb') as f:
            need(hashlib.file_digest(f,'sha256').hexdigest()==sha,'changed data')
        temp.unlink()
    else:
        temp.rename(path)
    with path.open('rb') as f:
        packed=hashlib.file_digest(f,'sha256').hexdigest()
    print('PASS',code,'P',len(pid),'X',len(xid),'rep',len(g.order),'unit',g.unit,
          'answers',m,'active',pairs,'rawBytes',size,'bytes',path.stat().st_size,
          'sha256',packed,'rawSHA256',sha,'time',round(time.monotonic()-tic,2),
          'ru_maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

