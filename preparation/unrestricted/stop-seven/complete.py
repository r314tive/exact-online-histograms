"""Width 188, price 14 on a full slice. Exact arithmetic on both sides of the plateau.

The option --emit B P Q outputs one machine for Lq <= B.
Add --exact to impose Lq = B. Use 1/44 or a larger rational for B,
or a named junction Bstar, Bb, Bt, Bc or Bp. P and Q have four
nonnegative rational entries separated by commas and summing to one.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy,os,sys,argparse
from itertools import product,combinations
from contextlib import redirect_stdout
from collections import Counter
if not __debug__:raise SystemExit('use python3 -IBS')
pen=runpy.run_path(str(Path(__file__).with_name('pencil.py')))
env=pen['env']
s=env['s']
sec=env['sec']
field=env['field']
cap=env['cap']
early=runpy.run_path(str(Path(__file__).with_name('sentries.py')))['early']
key=env['key']
clip=env['clip']
vertices=s['vertices']
quarter=s['quarter']
special={**s['special'],**env['special']}
B0=env['B0']
Bc=env['Bc']
Bp=env['limit']
Be=Q(9,212)
assert B0<Bc<Bp<Be and Be==cap(Q(119,6))
def tilted(doc,axes,t,m,rate,B):
    env['check_motion'](doc,axes,t,rate)
    base=field['apply'](doc,axes,m)
    assert B>rate
    def use(p,q):
        obj=base(p,q)
        h=min(clip,(B-rate)*q[2])
        for i,v in t.items():
            for c,row in enumerate(obj['layers'][2][i]['read']):
                for j,sign in ((1,1),(2,-1)):
                    k=key(j,c)
                    x=base.num(row[k])+v*sign*h
                    assert 0<x<1
                    row[k]=str(x)
        return obj
    use.radicand=m
    use.num=base.num
    use.tilt_rate=rate
    return use
def edge(B,exact):
    if B<Be:
        d=Q(75,2)-Q(3,4)/B
        assert Q(21,2)<=d<Q(119,6)
        D=12*d/17
        doc,axes=pen['interpolate']('short',d)
        return 'edge',(2/D,B,2/D),field['apply'](doc,axes,getattr(d,'m',0))
    doc,axes=pen['interpolate']('short',Q(119,6))
    if not exact or B==Be:
        return 'floor',(Q(1,7),Be,Q(1,7)),field['apply'](doc,axes,0)
    t={177:Q(1),178:Q(-3,5),182:Q(-1),183:Q(3,5)}
    use=tilted(doc,axes,t,0,Q(1,36),B)
    return 'floor-tilt',(Q(1,7),B,max(Q(1,7),B)),use
def select(B,exact=False):
    if B in s['special'].values() or B<B0:return s['select'](188,B,False,exact)
    if B>=Bp:return edge(B,exact)
    return env['choose'](B,exact)
def print_one(B,p,q,exact=False):
    with redirect_stdout(sys.stderr):
        name,costs,use=select(B,exact)
        doc=use(p,q)
        assert early(doc)
        raw=sec['normalize'](doc)
        s['verify_one'](raw,p,q,188,name,use)
        print('radicand',getattr(use,'radicand',65521 if name=='radical' else 0))
        print('PASS select 188',B,name,'Lp Lq L',*costs)
    sys.stdout.buffer.write(raw)
def exercise(B,exact=False,full=False,choose=select,common=None,width=188):
    if choose is select and (B in s['special'].values() or B<B0):
        return s['exercise'](188,B,False,exact,full)
    name,costs,use=choose(B,exact)
    x,y,z=costs
    assert y<=B and (not exact or y==B)and max(x,y)==z
    ref=None
    n=0
    def read(p,q):
        nonlocal n,ref
        result=use(p,q)
        if ref is None:
            assert early(result)
            ref=result['layers'][:2]
        assert result['layers'][:2]==ref
        assert len(result['layers'][2])==width
        if full:s['rad']['verify'](sec['normalize'](result),p,q,width,use.radicand)
        n+=1
        return result['layers'][2]
    def distance(a,b):return s['distance'](a,b,use.num)
    corners={(i,j):read(vertices[i],vertices[j])for i,j in product(range(4),repeat=2)}
    P,Qa=Counter(),Counter()
    for i,j in combinations(range(4),2):
        for k in range(4):
            P|=Counter(distance(corners[i,k],corners[j,k]))
            Qa|=Counter(distance(corners[k,i],corners[k,j]))
    if hasattr(use,'tilt_rate')or name=='tilt':
        rate=getattr(use,'tilt_rate',Bc)
        u=Q(1) if y-rate<=clip else clip/y
        assert u>0
        ratios=distance(read(vertices[0],(1-u,Q(),u,Q())),corners[0,0])
        assert ratios[177]==u*y
        for i,r in ratios.items():Qa[i]=max(Qa[i],r/u)
    if common is None:common=int(B>=Bp)
    assert len(P)==14 and len(Qa)==8 and len(P.keys()&Qa.keys())==common
    assert max(P.values())==x and max(Qa.values())==y and max((P+Qa).values())==z
    p=tuple(Q(i,17)for i in (0,2,4,11))
    q=tuple(Q(i,13)for i in (1,1,6,5))
    a=read(p,q)
    b=read(quarter,quarter)
    for i,v in distance(a,b).items():
        dp,dq=(sum(max(Q(),u-w)for u,w in zip(vv,quarter))for vv in (p,q))
        assert i in P or i in Qa
        assert v<=P[i]*dp+Qa[i]*dq<=z*max(dp,dq)
    print('PASS select',width,B,exact,name,'Lp Lq L',*costs,'price',22-common,'profiles',n,'decodes',n if full else 0,flush=True)
def near(a):
    floor=10**30
    l,r=0,floor
    while r>l+1:
        m=(l+r)//2
        if Q(m,floor)<a:l=m
        else:r=m
    return Q(l,floor),Q(r,floor)
def cases():
    for b in (Q(1,44),*s['special'].values(),B0,cap(Q(13))):yield b,True
    for b in (Bc,Bp,Be):
        u,v=near(b)
        for t in (u,b,v):yield t,True
        yield b,False
    for b in (Q(1,32),cap(Q(16)),Q(1,20),Q(1,7),Q(1,2),Q(10**30)):
        yield b,True
        yield b,False
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true',help='check exact laws for all test points')
    mode.add_argument('--emit',nargs=3,metavar=('B','P','Q'))
    parser.add_argument('--exact',action='store_true')
    arg=parser.parse_args()
    if not arg.emit:
        if arg.exact:parser.error('expected --emit')
        for b,exact in cases():exercise(b,exact,arg.all)
        return
    b,p,q=arg.emit
    try:
        B=special[b]if b in special else Q(b)
        p,q=map(sec['vector'],(p,q))
        print_one(B,p,q,arg.exact)
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
if __name__=='__main__':main()
