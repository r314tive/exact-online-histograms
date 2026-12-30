"""Select a machine on the sharp parts of the cost-14 frontiers.
Run with: python3 -IBS choose.py --emit N B P Q
Profiles P and Q have four comma-separated rational entries each. A cap B
means Lq <= B. --exact requests Lq = B, including above the plateau.
--price21 limits the number of varying responses on the full product to 21.
For widths 187 and 189 either convention is sharp throughout. Width 188
is supported through the algebraic endpoint Bt. Bstar, Bb, Bt name
three irrational caps. Machine entries are rational strings or a~b
for a+b*sqrt(m), with the common radicand m reported on stderr.
See README for the model.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from functools import lru_cache
from contextlib import redirect_stdout
from collections import Counter
import argparse,runpy,sys,os
if not __debug__:raise SystemExit('run with assertions enabled')
here=Path(__file__).resolve().parent
U=here.parent
arc=runpy.run_path(str(here/'arc.py'))
sec=arc['sec']
rad=runpy.run_path(str(here/'radical.py'))
real=rad['num']
continuation=runpy.run_path(str(here/'exact_curve.py'))
special={'Bstar':rad['Bstar'],'Bb':continuation['Bb'],'Bt':continuation['Bt']}
one=runpy.run_path(str(U/'plateau'/'exact-q.py'))
eight=runpy.run_path(str(U/'limit188'/'arc.py'))
nine=runpy.run_path(str(U/'limit189'/'arc.py'))
wide=runpy.run_path(str(U/'wide188'/'arc.py'))
high=runpy.run_path(str(U/'read-limit89'/'exact-q.py'))
quarter=(Q(1,4),)*4
vertices=[sec['unit'](i)for i in range(1,5)]

def check_domain(N,B,price21):
    if N not in {187,188,189}:raise ValueError('N must be 187, 188, or 189')
    if price21 and N!=187:raise ValueError('--price21 currently supports N=187')
    if B<({187:Q(3,122) if price21 else Q(3,130),188:Q(1,44),189:Q(3,134)})[N]:
        raise ValueError('infeasible cap for these parameters')
    if N==188 and B not in special.values() and B>special['Bt']:
        raise ValueError('outside the certified interval, optimality not asserted')

def curve(N,B,price21=False,exact=False):
    check_domain(N,B,price21)
    b=B if exact or N==188 else min(B,Q(1,27) if N==187 else Q(9,310))
    d=Q(75,2)-Q(3,4)/b
    if N==187:
        if price21 or d>Q(96,13):
            segment='flat'
            cost=max(Q(11,6)/(d-4),Q(23,6)/d,Q(2,9))
        else:
            segment='two'
            cost=4/d
    elif N==188 and 22*d*d-161*d-450>0:
        name,x,D=continuation['options'](d)
        segment='curve-'+name
        cost=2/D
    elif N==188 and d>Q(28,3):
        segment='radical'
        cost=2/d
    elif N==188 and d>5:
        i=next(i for i,s in enumerate(wide['segments'])if s[0]<=d<=s[1])
        segment='wide'+str(i)
        cost=2/d
    elif N==188:
        segment='four-cycle' if d>Q(19,4) else 'triangle'
        cost=min(Q(15,2)/d-1,17/d-3)
    else:
        segment='pair' if d<=5 else ('high' if d<=Q(25,3) else 'cap' if d<=Q(35,3) else 'tilt')
        cost=max(9/d-Q(3,2),Q(5,3)/d,Q(1,7))
    return segment,d,(cost,b,max(cost,b))

@lru_cache(maxsize=12)
def params(segment):
    if segment=='two':return arc['user_tables']()
    if segment.startswith('wide'):return wide['certify'](wide['segments'][int(segment[-1])])
    if segment in ('four-cycle','triangle'):return eight['certify'](segment=='four-cycle')
    if segment in ('pair','high'):
        lo,hi,left,right=nine['segments'][int(segment=='high')]
        a=nine['a']
        ends=[a['load'](str(nine['here']/name))for name in (left,right)]
        rho=nine['ratios'](ends,lo,hi)
        a['common_minima'](ends)
        nine['bound'](ends,rho,lo,hi)
        return ends,rho,lo,hi
    raise AssertionError(segment)

def coeffs(segment,d):
    if segment=='cap':
        doc,z=high['env']['build'](d)
        return doc,{(t,l,c,j):tuple(map(Q,v)) for t,l,c,j,*v in z}
    data=params(segment)
    if segment=='two':
        doc,axes=arc['data'](d,data)
        arc['slopes'](d,axes)
        return doc,axes
    if segment in ('four-cycle','triangle') or segment.startswith('wide'):
        doc,z=eight['build'](d,data)
        return doc,{(t,l,c,j):tuple(map(Q,v)) for t,l,c,j,*v in z}
    return nine['data'](d,*data)

def select(N,B,price21=False,exact=False):
    segment,d,costs=curve(N,B,price21,exact)
    if segment=='radical':
        use=rad['builder'](d)
    elif segment.startswith('curve-'):
        use=continuation['build'](d)
    elif segment=='flat':
        def use(p,q):
            doc,c=one['point'](costs[1],p,q)
            assert c==costs
            return doc
    elif segment=='tilt':
        def use(p,q):return high['point'](B,p,q)
    else:
        doc,axes=coeffs(segment,d)
        def use(p,q):return sec['lift'](doc,axes,p,q)
    return segment,costs,use

def tvar(a,b):return sum(max(v-b.get(k,0),0) for k,v in a.items())
def seen(row,real=real):
    x=Counter({j:real(v) for j,v in row['skip'].items()})
    return [x+Counter({j:real(v)for j,v in z.items()})for z in row['read']]
def distance(t,u,real=real):
    ds={}
    for i,(r,s) in enumerate(zip(t,u,strict=True)):
        if r==s:continue
        z=max(tvar(a,b) for a,b in zip(seen(r,real),seen(s,real),strict=True))
        if z:ds[i]=z
    return ds

def verify_one(raw,p,q,N,segment,use):
    if hasattr(use,'radicand'):return rad['verify'](raw,p,q,N,use.radicand)
    return (rad if segment=='radical' else sec)['verify'](raw,p,q,N)

def exercise(N,B,price21=False,exact=False,full=False):
    segment,costs,use=select(N,B,price21,exact)
    real_here=getattr(use,'num',real)
    x,y,z=costs
    assert y<=B and (not exact or y==B) and max(x,y)==z
    ref=None
    def read(p,q):
        nonlocal ref
        doc=use(p,q)
        if ref is None:ref=doc['layers'][:2]
        assert ref==doc['layers'][:2]
        if full:verify_one(sec['normalize'](doc),p,q,N,segment,use)
        return doc['layers'][2]
    actual={}
    for i,j in product(range(4),repeat=2):
        actual[i,j]=read(vertices[i],vertices[j])
    P,Qa=Counter(),Counter()
    for i,j in combinations(range(4),2):
        for k in range(4):
            P|=Counter(distance(actual[i,k],actual[j,k],real_here))
            Qa|=Counter(distance(actual[k,i],actual[k,j],real_here))
    checks=16
    if segment=='tilt' or (N==187 and y>Q(1,27)):
        t=min(Q(1,3),Q(1,200)/(y-Q(1,35 if N==187 else 36)))
        a=read(vertices[0],(t,Q(),Q(),1-t))
        b=actual[0,3]
        for j,v in distance(a,b,real_here).items():
            Qa[j]=max(Qa[j],v/t)
        checks+=1
    assert len(P)==14 and len(Qa)==8 and len(P.keys()&Qa.keys())==int(segment=='flat')
    assert max((P+Qa).values())==z
    assert (max(P.values()),max(Qa.values()))==(x,y)
    p=tuple(Q(i,17)for i in (0,2,4,11))
    q=tuple(Q(i,13)for i in (1,1,6,5))
    a=read(p,q)
    b=read(quarter,quarter)
    for i,v in distance(a,b,real_here).items():
        dp,dq=(sum(max(Q(),u-w)for u,w in zip(vv,quarter))for vv in (p,q))
        assert i in P or i in Qa
        assert v<=P[i]*dp+Qa[i]*dq<=z*max(dp,dq)
    print('PASS select',N,B,price21,exact,segment,'Lp Lq L',*costs,'price',len(P.keys()|Qa.keys()),
          'profiles',checks+2,'decodes',checks+2 if full else 0,flush=True)

def cases():
    for yes,ds in [(False,[5,Q(96,13)-Q(1,1000),Q(96,13),Q(96,13)+Q(1,1000),Q(23,3),Q(69,4)]),
                   (True,[7,Q(96,13),12])]:
        for d in ds:yield 187,Q(3)/(150-4*d),yes,False
    for yes,ex,b in [(False,False,4),(True,True,Q(1,25)),(False,True,Q(2,9)),(True,True,10000)]:
        yield 187,Q(b),yes,ex
    for n,ds in [(188,[Q(9,2),Q(19,4),Q(19,4)+Q(1,1000),5,Q(6),Q(25,3),Q(17,2),9,Q(91,10),Q(459,50),Q(37,4),Q(28,3)]),
                 (189,[4,Q(44,9),Q(44,9)+Q(1,1000),5,Q(25,3),Q(10),Q(35,3)])]:
        for d in ds:yield n,Q(3)/(150-4*d),False,True

    for d in (Q(47,5),Q(379,40),rad['H']):
        yield 188,3/(150-4*d),False,True
    for b in (Q(1,34),Q(1,7),Q(7,3),Q(10**8)):yield 189,b,False,True
    yield 189,Q(10),False,False

def arc_cases():
    # Evaluate all algebraic knots and a point between each two in order.
    scale=10**30
    for d in [Q(19,2),Q(10),Q(2355,232),Q(32,3),continuation['db'],
              Q(1069,100),Q(4063,380),Q(11),Q(1071,94),Q(23,2),
              *(continuation['from_D'](z)for z in [Q(2029,200),Q(203,20),Q(132,13)]),
              Q(12),Q(25,2),Q(12)+Q(1,scale),continuation['dt']]:
        yield 188,3/(150-4*d),False,True

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true',help='check complete laws at all test profiles')
    mode.add_argument('--emit',nargs=4,metavar=('N','B','P','Q'))
    parser.add_argument('--price21',action='store_true')
    parser.add_argument('--exact',action='store_true')
    arg=parser.parse_args()
    if not arg.emit:
        if arg.price21 or arg.exact:parser.error('expected --emit with --price21 or --exact')
        for case in (*cases(),*arc_cases()):exercise(*case,full=arg.all)
        return
    n,b,p,q=arg.emit
    try:
        N=int(n)
        B=special[b] if N==188 and b in special else Q(b)
        p,q=map(sec['vector'],(p,q))
        check_domain(N,B,arg.price21)
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
    with redirect_stdout(sys.stderr):
        segment,costs,use=select(N,B,arg.price21,arg.exact)
        raw=sec['normalize'](use(p,q))
        verify_one(raw,p,q,N,segment,use)
        print('radicand',getattr(use,'radicand',65521 if segment=='radical' else 0))
        print('PASS select',N,B,segment,'Lp Lq L',*costs)
    sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
