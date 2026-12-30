"""Width 188 with an additional product price cap of 21.

Use --emit B P Q to request a machine with Lq <= B, or --exact for
Lq=B. The symbols Ba, Bm, Br stand for the three irrational junctions.
P and Q are lists of four comma-separated rational entries.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy, os, sys, argparse
from contextlib import redirect_stdout
from functools import lru_cache
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
c=runpy.run_path(str(Path(__file__).with_name('complete.py')))
pen=c['pen']
env=c['env']
sec=c['sec']
field=c['field']
cap=c['cap']
sqrt=field['sqrt']
moving=runpy.run_path(str(U/'moving21/family.py'))
Da=(105+sqrt(9105))/20
Dm=3+3*sqrt(22)/2
da=(9+sqrt(9105))/8
dm=(97-15*sqrt(22))/2
dr=17*Dm/12
Ba,Bm,Br=map(cap,(da,dm,dr))
special={'Ba':Ba,'Bm':Bm,'Br':Br}
assert 13<da<Q(131,10)<dm<dr
assert 5*Da==2*(da+12) and 5*Da*(Da-9)==3*(da+4)
assert 2*Dm**2-12*Dm==81 and 5*Dm*(Dm-9)==3*(dm+4)
@lru_cache(maxsize=3)
def build(D):
    doc,axes=moving['build'](D)
    if D in (Da,Dm):
        old=moving['load']('join' if D==Da else 'end')
        assert [doc,axes]==list(old)
    return doc,axes
def use_D(D):
    return field['apply'](*build(D),getattr(D,'m',0))
def constant(B,exact):
    if not exact or B==Bm:return 'fixed',(2/Dm,Bm,2/Dm),use_D(Dm)
    a=5*Dm/2-12
    M=Q(75,2)-a
    t={177:Q(1),178:-M/45,182:Q(-1),183:M/45}
    assert cap(a)<Bm<B
    use=c['tilted'](*build(Dm),t,22,cap(a),B)
    return 'moving-tilt',(2/Dm,B,2/Dm),use
def select(B,exact=False):
    if B<Q(3,130):raise ValueError('infeasible cap at width 188 and price 21')
    d=Q(75,2)-Q(3,4)/B
    if d<Q(25,3):
        k='entry'if d<=Q(17,3)else 'whole'if d<=Q(85,11)else 'away'
        x=1/pen['seg'][k][-1](d)
        return k,(x,B,x),field['apply'](*pen['interpolate'](k,d),0)
    if d<=12:D=4*d/5
    elif 4*d*d-9*d-564<=0:D=2*(d+12)/5
    elif d>=dr:return c['edge'](B,exact)
    elif d>=dm:return constant(B,exact)
    else:
        z=2265+60*d
        D=(45+sqrt(z.numerator*z.denominator)/z.denominator)/10
    assert moving['params'](D)[2]==d
    return 'moving',(2/D,B,2/D),use_D(D)
def cases():
    for d in (5,Q(16,3),Q(17,3),6,Q(85,11),8,Q(25,3),Q(41,4),12,Q(25,2),13,Q(261,20),Q(131,10),Q(40,3),14,15,Q(119,6)):
        yield cap(Q(d)),True
    for b in (Ba,Bm,Br):
        l,r=c['near'](b)
        for t in (l,b,r):yield t,True
    for b in (cap(Q(14)),Q(1,10),Q(10**30)):
        yield b,False
        yield b,True
    yield cap(Q(79676063,6253000)),True
def exercise(B,exact=False,full=False):
    return c['exercise'](B,exact,full,choose=select,common=1)
def print_one(B,p,q,exact=False):
    with redirect_stdout(sys.stderr):
        name,costs,use=select(B,exact)
        doc=use(p,q)
        assert c['early'](doc)
        raw=sec['normalize'](doc)
        c['s']['rad']['verify'](raw,p,q,188,use.radicand)
        print('radicand',use.radicand)
        print('PASS select 188 price 21',B,name,'Lp Lq L',*costs)
    sys.stdout.buffer.write(raw)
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
