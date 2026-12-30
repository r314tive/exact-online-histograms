"""Replay the symbolic projection, checking every discarded row exactly.
Also recover orientations for rational pairs by reversing Fourier-Motzkin."""
from pathlib import Path
import runpy, json, hashlib, sys, os, platform
from fractions import Fraction as Q
from itertools import combinations, permutations
if not __debug__:raise SystemExit('enable assertions')
wd=Path(__file__).resolve().parent
proj=runpy.run_path(str(wd/'projection.py'))
L,E,project=[proj[k]for k in ('L','E','project')]
price=runpy.run_path(str(wd/'price.py'))
I=(1,2,3,4)
def replay(g,verbose=False):
    data=(wd/f'proof{g}.json').read_bytes()
    book=json.loads(data);assert len(book)==5
    proofs=iter(book)
    stages=[]
    def exact_prune(rows):
        d=len(next(iter(rows)));C=E(0,d)
        base=[C]+[E(i,d)for i in range(1,7)]+[4*C-E(i,d)-E(i+1,d)-E(i+2,d) for i in [1,4]]
        assert all(len(s)==d for s in rows)
        full=base+sorted(rows);seen=set()
        for i,terms in next(proofs):
            assert len(base)<=i<len(full) and i not in seen
            seen.add(i)
            val=[Q()]*d
            for j,a,b in terms:
                assert 0<=j<len(full) and j not in seen and a>0 and b>0
                t=Q(a,b)
                for k,r in enumerate(full[j]):val[k]+=t*r
            assert tuple(val)==full[i]
        st={s for i,s in enumerate(full)if i>=len(base) and i not in seen}
        stages.append(st)
        return st
    rows=project(set(range(1,g+1)),verbose=False,prune=exact_prune)
    assert len(stages)==5 and next(proofs,None) is None
    d=7;C=E(0,d);want=set()
    for s,t in [(0,1),(1,0)]:
        def point(z):
            p={i:E(i+3*z,d)for i in (1,2,3)}
            p[4]=4*C-p[1]-p[2]-p[3]
            return p
        p=point(s);u=point(t);delta={i:p[i]-u[i]for i in I}
        if g==1:
            i=1
            for j,k,l in permutations((2,3,4)):
                want.update([7*C-2*(delta[i]+delta[j]),7*C-p[i]-delta[j]+delta[l],
                             7*C-p[i]-2*delta[j],7*C-p[i]-u[j]])
        else:
            for i,j in [(1,2),(2,1)]:
                want.update([7*C-2*(delta[i]+delta[j]),7*C-2*delta[i]-p[j]])
                for k in (3,4):
                    want.update([3*C-delta[k],3*C-delta[i]-delta[k]])
    assert rows=={r.prim() for r in want},(rows-want,want-rows)
    if verbose:
        print('PASS g',g,'auxiliary stages',list(map(len,stages)),'exact Farkas rows',sum(map(len,book)),'inequalities',len(rows),hashlib.sha256(data).hexdigest())
    return stages
def dot(r,args):
    assert len(r)==len(args)
    return sum(a*b for a,b in zip(r,args))
def extend(stages,p,u):
    vals=[1,*(4*p[i]for i in (1,2,3)),*(4*u[i]for i in (1,2,3))]
    if any(dot(r,vals)<0 for r in stages[-1]):return None
    for rows in reversed(stages[:-1]):
        d=len(next(iter(rows)))
        score=lambda i:sum(r[i]>0 for r in rows)*sum(r[i]<0 for r in rows)
        k=min(range(7,d),key=score)
        lo=[];hi=[]
        for r in rows:
            rhs=-dot(r.drop(k),vals)
            if r[k]>0:lo.append(Q(rhs,r[k]))
            elif r[k]<0:hi.append(Q(rhs,r[k]))
            else:assert rhs<=0
        assert max(lo)<=min(hi)
        vals.insert(k,(max(lo)+min(hi))/2)
        assert all(dot(r,vals)>=0 for r in rows)
    return vals
def orientations(p,u,G,allstages):
    # Relabel the chosen good set first, then transport back to original labels.
    g=len(G);assert g in (1,2)
    src=sorted(G)+sorted(set(I)-set(G))
    P=[{j:x[src[j-1]] for j in I} for x in (p,u)]
    vals=extend(allstages[g],*P)
    if vals is None:return None
    ys=[{},{}]
    for c in I:
        i,j,k=sorted(set(I)-{c})
        loc=[]
        for h in (0,1):
            t=vals[7+2*h:9+2*h];t.append(-sum(t))
            def shift(a,b):return t[((a-1)^(b-1))-1]/4
            x={(a,b):P[h][a]+P[h][b]+shift(a,b)for a,b in permutations(I,2)}
            z={i:Q(),j:shift(i,j),k:-shift(k,i)}
            lin={}
            for a,b in [(i,j),(j,k),(k,i)]:
                lin[a,b]=P[h][b]+z[b],1
                lin[b,a]=P[h][a]-z[a],-1
            for a in (i,j,k):
                lin[a,c]=x[a,c],0
                lin[c,a]=Q(),0
            loc.append(lin)
        lows=[];highs=[]
        for lin in loc:
            lows.append(max(-v for v,r in lin.values() if r==1))
            highs.append(min(v for v,r in lin.values()if r==-1))
        lo=[lows[0]-highs[1]];hi=[highs[0]-lows[1]]
        for a,b in loc[0]:
            if a>g:continue
            v0,r=loc[0][a,b];v1,r1=loc[1][a,b];assert r==r1
            if r:
                lo.append(-Q(3,4)-r*(v0-v1));hi.append(Q(3,4)-r*(v0-v1))
            else:assert abs(v0-v1)<=Q(3,4)
        assert max(lo)<=min(hi)
        gap=(max(lo)+min(hi))/2
        t0=max(lows[0],lows[1]+gap);t1=t0-gap
        for h,t in enumerate((t0,t1)):
            assert lows[h]<=t<=highs[h]
            for (a,b),(v,r) in loc[h].items():
                ys[h][src[a-1],src[b-1],src[c-1]]=v+r*t
    for y,p0 in zip(ys,(p,u)):
        assert min(y.values())>=0
        for i in I:
            assert sum(y[i,j,j]for j in I if i!=j)==1+2*p0[i]
            for c in I:
                assert sum(y[i,j,c]for j in I if i!=j)==int(i!=c)
                for j in set(I)-{i}:assert y[i,j,c]+y[j,i,c]==y[i,j,j]
    for i in G:
        assert all(sum(min(y[i,j,c] for y in ys)for j in I if i!=j)>=Q(1,4)for c in set(I)-{i})
    return ys
if __name__=='__main__':
    print(platform.platform(),sys.version.split()[0],'nice',os.nice(0) if hasattr(os,'nice') else 'unavailable')
    SS={g:replay(g,True)for g in [1,2]}
    for a,b,d in [('1,0,0,0','3/16,5/16,1/4,1/4',10),('9/20,9/20,1/20,1/20','1/20,1/20,9/20,9/20',10),
                  ('1,0,0,0','1/8,7/8,0,0',11),('1,0,0,0','0,1,0,0',12)]:
        p,u=map(price['parse'],(a,b));n,G=price['solution'](p,u)
        assert d==n,(d,n,a,b)
        assert not G or orientations(p,u,G,SS)
        print('PASS',a,b,'price',n,'good',G)
