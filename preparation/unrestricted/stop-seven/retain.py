"""A minimum-change realization of every strict width-189 improvement.
Use --emit B P Q for rational B with 3/98 <= B <= 54/1663.
Width bound 189, product price 21 and Lq=B are implicit.
"""
import os,sys,runpy,argparse
from pathlib import Path
from fractions import Fraction as Q
from contextlib import redirect_stdout
if not __debug__:raise SystemExit('use python3 -IBS')
u=Path(__file__).resolve().parents[1]
a=runpy.run_path(str(u/'moving19/audit.py'))
sel=runpy.run_path(str(u/'stop-seven/products.py'))
c=sel['c']
sec=c['sec']
R,H,t=a['R'],a['H'],a['cfg']
cap=t['cap']
def build(d,**options):
    return t['build'](d,two=True,q3=True,**options)
def select(B,exact=True):
    if not cap(Q(13))<=B<=cap(R):raise ValueError('require 3/98 <= B <= 54/1663')
    d=Q(75,2)-Q(3,4)/B
    doc,axes=build(d)
    f=max(Q(12,61),5/(d+12))
    use=c['field']['apply'](doc,axes,0)
    return 'retain',(f,B,f),use
def verify():
    old=a['load'](u/'moving21/thirteen.json.gz')
    fixed=tuple([*range(166),187])
    hi=build(H)
    assert hi==a['load'](u/'moving19/two.json.gz')
    assert all(l not in fixed for _,l,*_ in old[1])
    a['interval'](build(Q(13),anchor_only=True),hi,Y12=0)
    a['plateau'](hi,t['build'](R,two=True),Y12=0)
    for d in (Q(13),Q(105,8),H,Q(14),R):
        val=build(d)
        assert [l for l in fixed if val[0]['layers'][2][l]!=old[0]['layers'][2][l]]==[26,46]
        assert all(l not in fixed and l!=188 for _,l,*_ in val[1])
        _,p,q,_=a['check'](val,Y12=0)
        assert max(p.values())==max(Q(12,61),5/(d+12))
        assert max(q.values())==cap(d)
        assert c['early'](val[0])
        print('PASS 165 old stationary labels',d,cap(d))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--all',action='store_true')
    modes.add_argument('--emit',nargs=3,metavar=('B','P','Q'))
    args=parser.parse_args()
    if args.emit:
        try:
            b,p,q=args.emit
            B=Q(b)
            p,q=map(sec['vector'],(p,q))
            with redirect_stdout(sys.stderr):
                name,costs,use=select(B)
                doc=use(p,q)
                assert c['early'](doc)
                raw=sec['normalize'](doc)
                assert c['s']['rad']['verify'](raw,p,q,189,0)
                print('PASS select 189',B,name,'Lp Lq L',*costs)
            sys.stdout.buffer.write(raw)
        except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
        return
    verify()
    for b in (cap(Q(13)),cap(Q(105,8)),cap(H)-Q(1,10**30),cap(H),cap(H)+Q(1,10**30),cap(Q(14)),cap(R)):
        c['exercise'](b,True,args.all,choose=select,common=1,width=189)
    print('PASS alternate realization, weighted endpoints, centre, prices, stationary laws and exact Lq')
if __name__=='__main__':main()
