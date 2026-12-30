"""Exact response selector at a width bound of 187, 188 or 189.

Use --emit N B P Q for a rational B, or a supported junction name at
width 188. P and Q are lists of four comma-separated rational entries.
--price21 imposes the additional product bound. --exact requests Lq=B.
A smaller table may be returned when it achieves the optimum.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy, os, sys, argparse
from contextlib import redirect_stdout
from functools import lru_cache
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
budget=runpy.run_path(str(Path(__file__).with_name('budget.py')))
c=budget['c']
s=c['s']
sec=c['sec']
field=c['field']
cap=c['cap']
nine=runpy.run_path(str(U/'beta19/family.py'))
D0=Q(10)
D1=Q(61,6)
Bt=cap(Q(13))
Bu=cap(Q(161,12))
Bv=cap(Q(1037,72))
assert Bt<Bu<Bv<c['Be'] and Bu==Q(9,289)
@lru_cache(maxsize=3)
def build(D):
    raw=nine['build'](D)
    assert nine['parameters'](D)[0]==5*D/2-12
    return raw
def third(B,exact=False):
    if B<Bt:return budget['select'](B,exact)
    if B>=Bv:return c['edge'](B,exact)
    if B<=Bu:
        D=2*(Q(99,2)-Q(3,4)/B)/5
        assert D0<=D<=D1
        return 'gain',(2/D,B,2/D),field['apply'](*build(D),0)
    if not exact:
        return 'wide-fixed',(2/D1,Bu,2/D1),field['apply'](*build(D1),0)
    t={177:Q(1),178:Q(-289,540),182:Q(-1),183:Q(289,540)}
    use=c['tilted'](*build(D1),t,0,Bu,B)
    return 'wide-tilt',(2/D1,B,2/D1),use
def select(N,B,price21=False,exact=False):
    if N==188:
        return (budget if price21 else c)['select'](B,exact)
    if N==189 and price21:
        return third(B,exact)
    return s['select'](N,B,price21,exact)
def print_one(N,B,p,q,price21=False,exact=False):
    with redirect_stdout(sys.stderr):
        name,costs,use=select(N,B,price21,exact)
        doc=use(p,q)
        assert c['early'](doc)
        n=len(doc['layers'][2])
        assert n==N or (n==188 and N==189 and price21)
        raw=sec['normalize'](doc)
        s['verify_one'](raw,p,q,n,name,use)
        print('radicand',getattr(use,'radicand',65521 if name=='radical' else 0))
        print('PASS select',N,'actual',n,B,price21,exact,name,'Lp Lq L',*costs)
    sys.stdout.buffer.write(raw)
def cases():
    for d in (5,Q(17,3),Q(85,11),Q(25,3),12,13,Q(79,6),Q(53,4),Q(40,3),Q(161,12),
              Q(27,2),14,Q(1037,72),15,Q(119,6)):
        yield cap(Q(d)),True
    for b in (Bt,Bu,Bv):
        for v in (b-Q(1,10**30),b+Q(1,10**30)):yield v,True
    for b in (cap(Q(14)),Q(1,7),Q(10**30)):
        yield b,False
        yield b,True
def exercise(B,exact=False,full=False):
    width=189 if Bt<=B<Bv else 188
    return c['exercise'](B,exact,full,choose=third,common=1,width=width)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true',help='check exact laws for all 189/21 test points')
    mode.add_argument('--emit',nargs=4,metavar=('N','B','P','Q'))
    parser.add_argument('--exact',action='store_true')
    parser.add_argument('--price21',action='store_true')
    arg=parser.parse_args()
    if not arg.emit:
        if arg.exact or arg.price21:parser.error('expected --emit')
        for b,exact in cases():exercise(b,exact,arg.all)
        return
    n,b,p,q=arg.emit
    try:
        N=int(n)
        aliases=(budget if arg.price21 else c)['special'] if N==188 else {}
        B=aliases[b]if b in aliases else Q(b)
        p,q=map(sec['vector'],(p,q))
        print_one(N,B,p,q,arg.price21,arg.exact)
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
if __name__=='__main__':main()
