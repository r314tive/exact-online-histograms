"""Produce sparse Farkas certificates for one-row exchanges.
Run audit.py afterwards for an independent exhaustive check without an LP solver.
"""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os,platform,runpy,sys,time,json
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
O=runpy.run_path(str(here/'orders.py'))
P=O['P'];bits=O['bits']
def mask(S):return sum(1<<j for j in S)
def scan(g,m):
    t0=time.monotonic()
    groups,M,S,T=O['data'](g)
    full=(1<<len(groups))-1
    bound={2:13,3:11}[g]
    out=[]
    B={r for r,z in M.items() if z.bit_count()>m}
    mandatory=sorted(B)
    forced=B
    assert all({p[r]for r in forced}==forced for p in T)
    C=sorted(M.keys()-forced,key=lambda r:(-M[r].bit_count(),S[r].bit_count(),sum(map(abs,r)),r))
    if not C:return
    assert all(M[r].bit_count()<=m for r in C)
    global_rows=sorted(M)
    numbered={r:j+1 for j,r in enumerate(global_rows)}
    assert len(numbered)==len(global_rows)
    N=range(len(C));index={r:j for j,r in enumerate(C)}
    cover=[M[r] for r in C];support=[S[r]for r in C]
    table=[[index[p[r]]for r in C]for p in T]
    orbit=[min(p[j]for p in table)for j in N]
    to_min=[[p for p in table if p[j]==orbit[j]]for j in N]
    options=[[j for j in N if cover[j]>>i&1]for i in range(len(groups))]
    shared=[(-1,{0:1})]+[(0,P['sparse'](r))for r in mandatory]
    pos=[(0,P['sparse'](r))for r in C]
    neg=[(-1,P['sparse'](P['neg'](r)))for r in C]
    history={};stats=Counter()
    def report(what):
        print(what,'G size',g,'max coverage',m,'forced',len(forced),'unforced',len(C),
              dict(stats),'seconds',round(time.monotonic()-t0,2),flush=True)
    report('BEGIN')
    def unsat(A,yes):
        a=mask(A);sub=a
        while sub:
            for z in history.get(sub,()):
                if not z&~yes:stats['cached']+=1;return None
            sub=(sub-1)&a
        stats['simplex']+=1
        L=list(bits(yes))
        raw=[neg[j]for j in A]+shared+[pos[j]for j in L]
        w,proof=P['engine'](15,raw)
        if w is None:
            n0=len(A)+len(shared)
            assert proof and all(i>=0 and a>0 for i,a in proof.items())
            assert sum(a*raw[i][0]for i,a in proof.items())<0
            vec=[0]*15
            for i,a in proof.items():
                for x,y in raw[i][1].items():vec[x]+=a*y
            assert max(vec)<=0
            needed=[A[i]for i in proof if i<len(A)]
            extra=[L[i-n0]for i in proof if i>=n0]
            assert needed
            src=[-numbered[C[j]] for j in A]+[0]+[numbered[r]for r in mandatory]+[numbered[C[j]] for j in L]
            cert=sorted((src[i],v)for i,v in proof.items()if src[i])
            vec=[sum((1 if q>0 else -1)*global_rows[abs(q)-1][j]*v for q,v in cert) for j in range(15)]
            assert max(vec)<=0
            out.append(cert)
            if len(needed)<4:
                for p in table:
                    h=mask(p[j]for j in needed)
                    history.setdefault(h,set()).add(mask(p[j]for j in extra))
            return None
        raise AssertionError(('ONE_EXCHANGE_TEST_FAILED',A,list(map(str,w))))
    @lru_cache(maxsize=75000)
    def replace_one(j,rest):
        # For m=1, replacing row j in its own group suffices for all
        # single-row exchanges that improve the rank.
        i=cover[j].bit_length()-1
        rank=((rest|support[j]).bit_count(),support[j].bit_count())
        return mask(b for b in options[i] if ((rest|support[b]).bit_count(),support[b].bit_count())<rank)
    def positive(A,U):
        if m==1 and g==3:
            a,b,c,d=A
            x,y,z,t=map(support.__getitem__,A)
            return (replace_one(a,y|z|t)|replace_one(b,x|z|t)|
                    replace_one(c,x|y|t)|replace_one(d,x|y|z))
        yes=0
        for j in A:
            R=set(A)-{j}
            hit=scope=0
            for b in R:hit|=cover[b];scope|=support[b]
            anchor=any(cover[b].bit_count()==m for b in R)

            for b in N:
                if ((anchor or cover[b].bit_count()==m) and (cover[b]|hit)==full and ((scope|support[b]).bit_count(),-cover[b].bit_count(),support[b].bit_count())<
                    (U.bit_count(),-cover[j].bit_count(),support[j].bit_count())):yes|=1<<b
        return yes
    def redundant(A):
        for j in A:
            hit=0;big=False
            for i in A:
                if i!=j:hit|=cover[i];big|=cover[i].bit_count()==m
            if big and hit==full:return True
        return False
    seen=set()
    def visit(a,A,hit,U):
        if hit==full:
            if U.bit_count()<=bound:return
            stats['raw']+=1
            J=tuple(sorted(A))
            assert J[0]==a
            if m!=1:
                if J in seen or redundant(A):return
                seen.add(J)
            # All images have least ID >=a. Only images attaining a can be cheaper.
            if any(tuple(sorted(p[k]for k in J))<J for j in J if orbit[j]==a for p in to_min[j]):return
            stats['classes']+=1
            positive_mask=positive(J,U)
            assert not positive_mask&mask(J)
            unsat(J,positive_mask)
            if stats['classes']%50000==0:report('STEP')
            return
        i=next(bits(hit^full))
        for j in options[i]:
            if orbit[j]>=a:visit(a,A+(j,),hit|cover[j],U|support[j])
    for a,z in enumerate(cover):
        if orbit[a]==a and z.bit_count()==m:visit(a,(a,),z,support[a])
    report('PASS')
    return out
if __name__=='__main__':
    print(platform.system(),platform.machine(),platform.python_version(),'nice',os.nice(0) if hasattr(os,'nice') else 'unavailable',flush=True)
    data={str(g):{str(m):scan(g,m) for m in count} for g,count in ((2,range(1,7)),(3,(1,2)))}
    payload=json.dumps(data,separators=(',',':')).encode()
    file=here/'proofs.json'
    if file.exists():assert file.read_bytes()==payload
    else:
        with file.open('xb') as f:f.write(payload)
    print('PASS regenerated',sum(len(L)for B in data.values()for L in B.values()),'certificates in',len(payload),'bytes')
