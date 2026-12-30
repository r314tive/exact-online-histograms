"""Exact interpolation and indistinguishable pairs for known minimum slices.

--basis D prints a rational list of additional queries completing the known
evaluations. --emit D B P Q prints one machine, with --hidden for the matching
alternative when the evaluations have deficient rank. Repeat --known for
each prescribed minimum point. All profile coordinates are rational.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys,os,runpy,argparse
from contextlib import redirect_stdout
from functools import lru_cache
from itertools import product, permutations
from math import comb,prod
if not __debug__:raise SystemExit('use python3 -IBS')
src=runpy.run_path(str(Path(__file__).with_name('closed.py')))
X,R,B0,r0,unit,checkpt,sec,rad,base,c,law,radius=(
    src[key] for key in ('X','R','B0','r0','unit','checkpt','sec','rad','base','c','law','radius'))
J=range(4)
verts=tuple(map(unit,J))
bar=(Q(1,4),)*4
def point(v):return ','.join(map(str,v))
@lru_cache(maxsize=24)
def exponents(d):
    if d<1:raise ValueError('degree must be positive')
    return tuple((i,j,k)for i in range(d+1)for j in range(d+1-i)for k in range(d+1-i-j))
def grid(d):
    return tuple(tuple(Q(x,d)for x in (*b,d-sum(b)))for b in exponents(d))
def evaluate(d,q):
    assert checkpt(q)
    powers=[[x**j for j in range(d+1)]for x in q[:3]]
    return tuple(powers[0][i]*powers[1][j]*powers[2][k]for i,j,k in exponents(d))
def add(pivots,row):
    r=list(row)
    for k in sorted(pivots):
        if r[k]:
            x=r[k]
            for i,y in enumerate(pivots[k][k:],k):
                if y:r[i]-=x*y
    k=next((k for k,y in enumerate(r)if y),None)
    if k is None:return False
    pivots[k]=tuple(x/r[k]for x in r)
    return True
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True)if u and v)
def kernel(d,pivots):
    m=len(exponents(d))
    for j in range(m):
        if j in pivots:continue
        row=[Q()]*m
        row[j]=Q(1)
        for k in sorted(pivots,reverse=True):
            row[k]=-dot(row,pivots[k])
        assert all(not dot(row,b)for b in pivots.values())
        # Each monomial and its TV Lipschitz constant are bounded by d.
        gain=d*sum(map(abs,row))
        yield tuple(x/gain for x in row)
def design(d,S):
    m=len(exponents(d))
    assert m==comb(d+3,3)
    pivots={}
    for q in S:add(pivots,evaluate(d,q))
    r=len(pivots)
    vanish=tuple(kernel(d,pivots))
    probes=tuple(q for q in grid(d)if add(pivots,evaluate(d,q)))
    assert len(pivots)==m==r+len(probes)==r+len(vanish)
    return r,probes,vanish
def cheb(d,x):
    a,b=Q(1),x
    for _ in range(d):
        a,b=b,2*x*b-a
    return a
def checkB(d,B):
    if d<1 or B<B0 or B>r0+Q(d*d,9):raise ValueError('use 9/212 <= B <= 1/36 + D^2/9 with D >= 1')
def coefficients(d,S,hidden):
    if not hidden:return ()
    vanish=design(d,S if S else (unit(0),))[2]
    if not vanish:raise ValueError('known evaluations already have full rank')
    return vanish[:1]
def values(d,B,p,q,vanish=()):
    checkB(d,B)
    assert checkpt(p)and checkpt(q)
    h=-(B-r0)*cheb(d,1-2*q[2])/(2*d*d)if B>B0 else Q()
    assert abs(h)<=Q(1,18)
    tau=min(Q(1,1000),B-B0)if B>B0 else Q(1,1000)
    v=evaluate(d,q)
    z=[dot(v,f)for f in vanish]
    assert all(abs(w)<=1 for w in z)
    u=p[1]*z[0]if len(z)==1 else sum(p[1]**i*w/(i*2**i)for i,w in enumerate(z,1))
    return h,tau*u/4,14 if not any(z)else (17 if B>B0 else 18)
def machine(d,B,p,q,vanish=()):
    h,t,price=values(d,B,p,q,vanish)
    obj=base(p,q)
    for direction,w in ((X,h),(R if B>B0 else X,t)):
        if not w:continue
        for (i,a,y),v in direction.items():
            assert a>=0
            row=obj['layers'][2][i]['read'][a]
            x=Q(row[y])+w*v
            assert 0<=x<=1
            if x:row[y]=str(x)
            else:del row[y]
    return obj,price
def count(d,B,S,hidden,p,q):
    v=coefficients(d,S,hidden)
    obj,price=machine(d,B,p,q,v)
    raw=sec['normalize'](obj)
    with redirect_stdout(sys.stderr):
        assert c['early'](obj)and rad['verify'](raw,p,q,188,0)
        print('PASS polynomial price',price,'degree <=',d,'hidden',hidden,'Lp Lq L',Q(1,7),B,max(B,Q(1,7)))
    sys.stdout.buffer.write(raw)
def checks():
    # The independent cardinal polynomials on the simplex lattice.
    def binomial(x,j):
        return prod((x-y)/(y+1)for y in range(j))
    for d in range(1,7):
        pts=grid(d)
        assert len(set(pts))==comb(d+3,3)
        for k,p in enumerate(pts):
            a=tuple(int(x*d)for x in p)
            for j,q in enumerate(pts):
                assert prod(binomial(d*x,b)for x,b in zip(q,a,strict=True))==int(k==j)
        for S in ((),(bar,),(unit(0),unit(1),unit(1),bar),
                  tuple((Q(j,d+2),Q(1)-Q(j,d+2),Q(),Q())for j in range(d+3))):
            r,probes,kern=design(d,S)
            assert all(not dot(f,evaluate(d,q))for q in S for f in kern)
            if len(S)>4:assert r==d+1
            if len(S)==1:
                assert r==1 and len(probes)==len(pts)-1
                omitted,=set(pts)-set(probes)
                a=tuple(int(x*d)for x in omitted)
                assert prod(binomial(d*x,b)for x,b in zip(S[0],a,strict=True))
            if S:
                last=design(d,S+probes[:-1])[2]
                assert len(last)==1 and dot(last[0],evaluate(d,probes[-1]))
        assert not design(d,pts)[1]
        print('PASS basis D',d,'M',len(pts),'edge rank',d+1,'cardinal pairs',len(pts)**2)
def exercise(full=False):
    checks()
    assert src['prove']()
    old,new=src['metrics']()
    ordinary=tuple(map(unit,J))
    total=0
    for d,B in [(1,B0),(1,Q(5,36)),(2,Q(1,8)),(2,Q(17,36)),(3,r0+1)]:
        checkB(d,B)
        S=(bar,unit(0))
        _,nodes,vanish=design(d,S)
        opp=coefficients(d,S+nodes[:-1],True)
        assert len(opp)==1 and vanish
        for v in (opp,vanish):
            for q in (*S,nodes[-1]):
                ref=[]
                for p in (bar,*ordinary):
                    obj,price=machine(d,B,p,q,v)
                    if full:
                        assert c['early'](obj)
                        assert rad['verify'](sec['normalize'](obj),p,q,188,0)
                    assert (price==14)==(q in S)
                    if q in S:assert obj==machine(d,B,p,q)[0]
                    ref.append(obj['layers'][2])
                    total+=1
                motions=set().union(*(c['s']['distance'](a,b)for a,b in permutations(ref,2)))
                assert motions>=old and motions<=old|new
                if len(v)==1:assert len(motions)==price
            # At the omitted grid point use enough p2 values to rule out
            # cancellation of a polynomial in p2 of degree len(v).
            coeffs=[dot(f,evaluate(d,nodes[-1]))for f in v]
            assert any(coeffs)
            assert any(values(d,B,(1-x,x,Q(),Q()),nodes[-1],v)[1]for x in
                       (Q(j,len(v))for j in range(1,len(v)+1)))
        if B>B0:
            samples=[]
            for u in (Q(),Q(1,10**8),Q(1,10**16)):
                q=(1-u,Q(),u,Q())
                obj,_=machine(d,B,unit(0),q,opp)
                samples.append(law(obj['layers'][2][177],2))
                if u:
                    a=radius(samples[0],samples[-1])/u
                    assert 0<a<=B
            assert a>B*(1-Q(1,10**12))
        print('PASS polynomial D',d,'B',B,'remaining cost',len(nodes),'invisible on M-1 points',len(S+nodes[:-1]))
    assert total==150
    print('PASS polynomial examples',total,'decoded',total if full else 0)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--all',action='store_true')
    modes.add_argument('--emit',nargs=4,metavar=('D','B','P','Q'))
    modes.add_argument('--basis',type=int,metavar='D')
    parser.add_argument('--known',action='append',type=sec['vector'])
    parser.add_argument('--hidden',action='store_true')
    a=parser.parse_args()
    S=tuple(a.known or ())
    try:
        if a.emit:
            d,b,p,q=a.emit
            count(int(d),Q(b),S,a.hidden,sec['vector'](p),sec['vector'](q))
        elif a.basis is not None:
            if a.hidden:parser.error('expected --emit')
            r,nodes,_=design(a.basis,S)
            print('M',r+len(nodes),'rank',r,'queries',len(nodes))
            for q in nodes:print(point(q))
        elif S or a.hidden:parser.error('expected --emit or --basis')
        else:exercise(a.all)
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
if __name__=='__main__':main()
