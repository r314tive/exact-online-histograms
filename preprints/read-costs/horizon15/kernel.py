"""Emit closed Lean terms for a proposed rational plan and its finite index sets."""
import gzip, time
def encode(b):
    return [len(b)]+[v for pair in b[::-1] for v in pair]
def row(b):
    return ' '.join(map(str,b))

def decideTree(p,seq,label,ty,l=0,r=None,limit=16):
    if r is None:r=len(seq)
    if r-l==1:return '(fun _ => '+seq[l]+')'
    name=f'{label}{l}r{r}'
    m=(l+r)//2
    a,b=decideTree(p,seq,label,ty,l,m,limit),decideTree(p,seq,label,ty,m,r,limit)
    expr=f'(branch {m} {a} {b})'
    if r-l>=limit or (l==0 and r==len(seq)):
        p(f'def {name} : Nat → {ty} := {expr}')
        return name
    return expr

def frames(case,N):
    perms=[]
    ids={}
    with gzip.open('export/'+case+'.perm.gz','rb') as f:
        size,m,k=map(int,f.readline().split())
        for i in range(size):
            it=map(int,f.readline().split())
            perm=tuple(next(it) for _ in range(5))
            perms.append(perm)
            swaps=[j for j in range(5) if perm[j]!=j]
            if len(swaps)==2 and swaps[1]==swaps[0]+1:
                ids[swaps[0]]=[next(it) for _ in range(N)]
    words={tuple(range(5)):[]}
    for base in perms:
        curr=list(base)
        seq=[]
        while any(curr[i]>curr[i+1] for i in range(4)):
            j=next(i for i in range(4) if curr[i]>curr[i+1])
            assert j in ids
            curr[j],curr[j+1]=curr[j+1],curr[j]
            seq.insert(0,j)
        words[base]=seq
    with gzip.open('export/'+case+'.frame.gz','rb') as f:
        size,length=map(int,f.readline().split())
        rows=[list(map(int,line.split())) for line in f]
        assert len(rows)==length
    return ids,rows,[words[x] for x in perms]

def source(case,d=10):

    f=gzip.open('export/'+case+'.txt.gz','rb')
    unit,nn,kk=map(int,f.readline().split())
    def bag(it):
        return [(next(it),next(it)) for _ in range(next(it))]
    ps=[]
    for i in range(nn):
        line=f.readline()
        t=int(line.partition(b' ')[0])
        if t>=d: continue
        it=iter(map(int,line.split()))
        assert i==len(ps) and next(it)==t
        b=next(it)
        actions=[b]
        for a in range(6):
            w=bag(it)
            m=bag(it)
            if t==d-1:m=[(i,sum(x[1] for x in m))]
            actions+=encode(w)+encode(m)
        ps.append(row(actions))
    ids,frameset,words=frames(case,len(ps))
    xs=[]
    rot=[]
    for i in range(kk):
        line=f.readline()
        t=int(line.partition(b' ')[0])
        if t>=d: break
        it=iter(map(int,line.split()))
        assert next(it)==t
        flag=next(it)
        if not flag: continue
        r=frameset[len(xs)]
        assert i==r[0]
        n=[next(it) for j in range(5)]
        nx=[next(it) for j in range(5)]
        ac,gr=bag(it),bag(it)
        nx=r[1::2]
        rt=r[2::2]
        if t==d-1:nx,gr,rt=[0]*5,[],[0]*5
        rot.append('Numeric.vec '+' '.join(f'g{i}' for i in rt))
        xs.append(row([t]+n+nx+encode(ac)+encode(gr)))
    f.close()
    return unit,ps,xs,ids,words,rot

def ranges(p,n,label,f,b,lo=0):
    def go(l,r):
        name=f'{label}{l}r{r}'
        if r-l<=b:
            rhs='Batch.leaf _ (by decide +kernel)'
        else:
            m=(l+r)//2
            a,c=go(l,m),go(m,r)
            rhs=f'Batch.join _ {a} {c}'
        p(f'theorem {name} : Batch.Block {f} {l} {r} := {rhs}')
        return name
    return go(lo,n)

def save(path,data):
    if path.exists():
        if path.read_bytes()!=data: raise ValueError(f'changed {path}')
    else:
        with path.open('xb') as f:f.write(data)
def note(*s):print(time.strftime('%FT%T%z'),*s,flush=True)
