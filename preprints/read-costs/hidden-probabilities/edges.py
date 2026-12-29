"""Provide optional hints for the coded transition checker."""
from collections import Counter
from kernel import encode, row, decideTree
def bag(it):
    # compact.encode reverses pairs. Data.bagR prepends them again.
    return [(next(it),next(it)) for _ in range(next(it))][::-1]

def hints(keys):
    assert all(0 <= p < 1048576 for p in keys)
    size=max(1,len(keys))
    while len({p % size for p in keys}) != len(keys):
        size+=1
    back=sum(p << (20*(p%size)) for p in keys)
    assert all(back >> (20*(p%size)) & 1048575 == p for p in keys)
    return (size,back)

def adapt(ps, xs, ids, words, rot, d, *, hash_only=False, mixed=False, verbose=True):
    assert 0 < len(ps) <= 1048576
    scale=[int(s.split(' ',1)[0]) for s in ps]
    links={}
    nodes=[]
    for s,r in zip(xs,rot,strict=True):
        it=iter(map(int,s.split()))
        hd=[next(it) for _ in range(11)]
        ac,gr=bag(it),bag(it)
        assert not list(it) and len(ac)==len(dict(ac))
        gs=[int(x[1:]) for x in r.split()[1:]]
        assert len(gs)==5
        nodes.append([hd,ac,gr,gs])
        if hd[0]+1 < d:
            for i,_ in ac:
                if i not in links:
                    it=iter(map(int,ps[i].split()))
                    assert next(it)==scale[i]
                    m=[]
                    for _ in range(6):
                        bag(it)
                        m.append(bag(it))
                    assert not list(it)
                    links[i]=m
    def rename(p,seq):
        for j in seq:
            p=ids[j][p]
        return p
    def incoming(x,a):
        hd,ac,gr,gs=nodes[x]
        return gr+[(p,n*m) for i,m in ac for h in (0,a+1) for p,n in links[i][h]]
    flags=[]
    zero=(0,0)
    codes=[[zero]*5 for _ in nodes]
    for lev in range(d-1):
        cand={}
        fails=Counter()
        edges=[]
        for x,(hd,ac,gr,gs) in enumerate(nodes):
            if hd[0]!=lev:
                continue
            for a,(child,g) in enumerate(zip(hd[6:],gs)):
                dest=nodes[child]
                assert dest[0][0]==lev+1
                # Lean evaluates gen[j0] * ... * gen[jk] right to left.
                seq=words[g]
                b=incoming(x,a)
                keys=[rename(p,reversed(seq)) for p,_ in b]
                cap=dict(dest[1])
                assert len(cap)==len(dest[1])
                need=Counter()
                for (p,n),q in zip(b,keys):
                    assert rename(q,seq)==p and scale[p]==scale[q]
                    need[q]+=n
                assert all(n<=cap[q]*scale[q] for q,n in need.items())
                edges.append((x,a,child,g))
                if len(keys)!=len(set(keys)):
                    fails['duplicates']+=1
                    continue
                prev=cand.get(child,[])
                n=min(len(keys),len(prev))
                if keys[:n]!=prev[:n]:
                    fails['incompatible']+=1
                    continue
                if len(keys)>len(prev):
                    cand[child]=keys
        ordered=not hash_only and not fails
        flags.append(ordered)
        if ordered or mixed:
            for child,keys in cand.items():
                ac=nodes[child][1]
                cap=dict(ac)
                chosen=set(keys)
                nodes[child][1]=[(p,cap[p]) for p in keys]+[(p,n) for p,n in ac if p not in chosen]
        sizes=[]
        for x,a,child,g in edges:
            seq=words[g]
            target=[(rename(q,seq),n) for q,n in nodes[child][1]]
            b=incoming(x,a)
            can=len(b)<=len(target) and all(p==q and n<=m*scale[p] for (p,n),(q,m) in zip(b,target))
            if ordered:
                assert can
            if not (ordered or (mixed and can)):
                code=hints({p for p,n in target})
                codes[x][a]=code
                sizes.append(code[0])
        if verbose:
            print('level',lev,'edges',len(edges),'aligned',len(edges)-len(sizes),'failures',dict(fails),
                  'buckets',sum(sizes),'max',max(sizes,default=0),flush=True)
    for i,(hd,ac,gr,gs) in enumerate(nodes):
        xs[i]=row(hd+encode(ac)+encode(gr))
    return flags,codes

def emit(p,flags,codes):
    mask=sum(1<<j for j,f in enumerate(flags) if f)
    p(f'def ordered (level : Nat) : Bool := (({mask} : Nat) >>> level) &&& 1 == 1')
    lines=['Numeric.vec '+' '.join(f'({q},{hex(w)})' for q,w in cs) for cs in codes]
    while len(lines)>1 and lines[-1]==lines[-2]:
        lines.pop()
    h=decideTree(p,lines,'edges_','(A → Nat × Nat)')
    p(f'def edgeCode (x : X) : A → Nat × Nat := {h} x.val')
