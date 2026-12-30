"""Recompute the affine consequences with the original exposed equations.
Uses only the project's constrained/face_check.py for the exposed LP.
Elimination, slack combination and support tests are independent.
"""
from pathlib import Path
from fractions import Fraction as Q
import os,sys,runpy,platform
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd,lcm
from hashlib import sha256
if not __debug__:raise SystemExit('use python3 -IBS')
root=Path(__file__).resolve().parents[2]
A=tuple(range(5));I=A[1:]
Y=list(combinations_with_replacement(A,5));ind={y:t for t,y in enumerate(Y)}
K={1:44,2:33,3:26,4:20}
a0={1:153,2:113,3:110,4:108}
def omit(*v):return [b for b in I if b not in v]
def word(*v):return tuple(sorted(v))
def U(i):return (0,*omit(i))
def V(i,j):return (0,0,*omit(i,j))
def W(i):return (0,*U(i))
def primitive(row):
    d=lcm(*(x.denominator for x in row.values()))
    v={k:int(x*d)for k,x in row.items()if x}
    g=gcd(*v.values())
    if g>1:v={k:x//g for k,x in v.items()}
    return v
def check():
    print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    for f in ('exact/data/machine179.json','constrained/mean-face.json','constrained/face_check.py'):
        print(f,sha256((root/f).read_bytes()).hexdigest())
    lp,_,allow=runpy.run_path(str(root/'constrained/face_check.py'))['exposed'](True)
    eqs=[]
    for r,(lo,hi)in zip(lp.rows,lp.bounds,strict=True):
        if lo!=hi:continue
        row={k:x for k,x in r.items()if k in allow}
        if lo:row[-1]=-lo
        eqs.append(primitive(row))
    freq=Counter(k for r in eqs for k in r)
    basis={}
    def reduce_row(v):
        while v:
            p=min((k for k in v if k in basis),key=lambda k:basis[k][0],default=None)
            if p is None:break
            r=basis[p][1]
            a,b=r[p],v[p]
            if a!=1:
                g=gcd(a,b)
                a//=g;b//=g
                if a!=1:v={k:x*a for k,x in v.items()}
            for k,x in r.items():
                z=v.get(k,0)-x*b
                if z:v[k]=z
                else:v.pop(k,None)
            if a!=1 and v:v=primitive(v)
        return v
    for v in sorted(eqs,key=len):
        t=reduce_row(v.copy())
        if not t:continue
        p=min((k for k in t if k!=-1),key=lambda k:(freq[k],abs(t[k]),-k))
        if t[p]<0:t={k:-x for k,x in t.items()}
        basis[p]=(len(basis),t)
    print('face equations',len(eqs),'rank',len(basis),'allowed',len(allow),'basis max width',max(len(t)for j,t in basis.values()),flush=True)
    assert len(eqs)==57799 and len(basis)==9024
    idx={lp.var[k]:k for k in allow if len(lp.var[k])==4 and reduce_row({k:1})}
    support={}
    for s,b,c,v in idx:
        if c!=-2:
            vv=list(Y[v])
            if c>=0:vv.remove(c)
            v=tuple(vv)
        support.setdefault((s,b),set()).add((c,v))
    def eq(n,*expr):
        r=Counter()
        for w,k in expr:
            if k in idx:r[idx[k]]+=w
        if n:r[-1]-=n
        rest=reduce_row(primitive(r))
        assert not rest,(expr,n,rest)
    # Every coefficient is in branch units normalized by 1/56.
    alpha=Q(123,112);beta=Q(69,56);gamma=Q(45,112);omega=Q(15,112)
    def P(s,b,v):return s,b,-2,v
    def S(s,b,v):return s,b,-1,ind[v]
    total=[]
    for i,k in K.items():
        w=a0[i];u=U(i)
        N=P(k,0,u);Q0=P(k+1,i,u)
        total.extend([(alpha,N),(alpha,S(k,0,W(i)))]+[(alpha,P(k,0,V(i,j)))for j in omit(i)])
        eq(9,(alpha,S(k,0,W(i))),(gamma,S(k+2,0,W(i))))
        pure=support[w,0]
        assert all(c in (-2,-1) for c,v in pure)
        # Enforce P_U(N)+T' = 13/2 + P_U(P*) + slack on z=(t_i^0,0).
        nonU=[(omega,(P if c==-2 else S)(w,0,v)) for c,v in pure if (c,v)!=(-2,u)]
        core=[(alpha,N),(beta,Q0),(-beta,P(k+1,0,u))]+[(-a,b)for a,b in nonU]
        eq(Q(13,2),*core)
        allowed={(-1,W(i)),(-2,u),*((-2,V(i,j))for j in omit(i))}
        assert support[k+1,-1]<=allowed
        common=support[k,0].intersection(*(support[k+1,j]for j in omit(i)))
        assert {(c,v)for c,v in common if c<0}==allowed
        print('row',i,'intersection at i',sorted((c,v)for c,v in common if c==i))
        assert {(c,v)for c,v in common if c==i}=={(i,U(i))}
        for j in omit(i):
            assert word(*V(i,j),i)!=W(i) and V(i,j)!=u
            R=P(k+1,j,u)
            gap=[*( (gamma/4,P(k+h,j,u))for h in (3,4,5)),
                 (omega/4,S(w,j,word(j,*u))),
                 *((omega/4,P(w,j,word(0,j,j,x)))for x in omit(i,j))]
            eq(Q(47,8),(beta,R),(-beta,Q0),*gap)
            eq(Q(5,8),*core,(beta,Q0),(-beta,R),*((-a,b)for a,b in gap))
    eq(50,*total)
    # Optional comparison of the two stationary rewrites with the old width-188
    # table. Here i=1, r=2; s and x are 3,4 in either order. The residual
    # variables are already removed by the exposed face at these coordinates.
    for s,x in [(3,4),(4,3)]:
        k=K[s];w=a0[s];u=U(s)
        a=(0,2,2,x);n=(2,2,3,4);b=(0,1,2,2)
        sigma=word(*u,2);skip=(0,0,2,2,x)
        eq(-2,(beta,P(k+1,2,u)),(-beta,P(k+1,s,u)),(beta,S(k+1,2,sigma)),
               *[(m,P(t,2,v)) for v in [b,a] for m,t in [(omega,w),(-gamma,k+2)]])
        eq(9,*[(m,P(K[j]+o,2,a))for j in (1,s)for o,m in [(0,alpha),(2,gamma)]])
        eq(9,*[(m,P(K[j]+o,2,b))for j in (3,4)for o,m in [(0,alpha),(2,gamma)]])
        eq(9,(alpha,S(k,2,sigma)),(gamma,S(k+2,2,sigma)))
        eq(9,(alpha,S(k,2,skip)),(alpha,S(K[1],2,skip)))
        # G=Delta_a-Delta_n on the three rows, as a coefficient function
        # on each available pure part, not just on the whole row.
        def delta(coor,part):
            c,v=part
            if c==-2:return 3*int(v==coor)
            if c!=-1:return 0
            return -sum(1+coor.count(h) for h in A if word(*coor,h)==v)
        G=lambda y:delta(a,y)-delta(n,y)
        for t in (k,k+2,K[1]):
            for z in support[t,2]:
                assert G(z)==3*(z==(-2,a))-2*(z==(-1,skip))-(t!=K[1] and z==(-1,sigma))
        assert (-1,skip)not in support[k+2,2]
        for j,h in K.items():
            for sb in [(h,-1),(h,0),(h+1,-1),(h+1,0),(h+1,j)]:
                assert all(G(z)==0 for z in support[sb])
    print('PASS two strict-improvement tests, all column sums, entrywise G at K and c, mover exclusion')
    print('PASS direct 5/8 lower slack, 47/8 upper slack, 13/2 centre proof, 9 skip, 50 budget, pure lambda and D_r supports at input r')
if __name__=='__main__':check()
