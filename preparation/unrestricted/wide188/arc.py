"""Width 188, 5 <= D <= 28/3. Rational endpoint certificates for real intervals.
--all verifies additional interiors. --affine D exports [machine, axes].
--emit D P Q exports an individual machine for comma-separated simplex vectors.
"""
from pathlib import Path
from contextlib import redirect_stdout, nullcontext
from fractions import Fraction as Q
import argparse,runpy,os,sys,json
if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
U=here.parent
arc=runpy.run_path(str(U/'limit188'/'arc.py'))
zero=arc['zero']
segments=[
 (Q(5),Q(25,3),'wide-5-6_25-1_3','flex-25_3-6_25-1_3'),
 (Q(8),Q(9),'broad-8-2_9-1_3','broad-9-2_9-1_3'),
 (Q(9),Q(459,50),"fast-9-100_459-47_153-1_3","fast-459_50-100_459-47_153-1_3"),
 (Q(459,50),Q(28,3),"fast-459_50-3_14-2_7-3_8","fast-28_3-3_14-2_7-3_8"),
]
def target(d):return 2/d,3/(150-4*d)
def test(sample,d):
    arc['recover'](sample,Q(5))
    costs=arc['metric'](arc['observe'](sample[2]))
    p,q=map(max,zip(*costs.values(),strict=True))
    assert (p,q)==target(d)
    assert all(costs[i]==(p,0)for i in (170,175,180,185))
    assert all(costs[i]==(0,q)for i in (167,172,177,182))
    assert costs[186]==costs[187]
    assert p>=q
    print('PASS d Lp Lq L special-TV',d,p,q,max(p,q),costs[186][0],flush=True)
    return costs
def certify(seg):
    lo,hi,L,R=seg
    print('SEGMENT',lo,hi)
    ends=[arc['load'](here/name)for name in (L,R)]
    ratio=arc['massratio'](ends)
    arc['minima'](ends)
    left,right=[test(entry,d)for entry,d in zip(ends,(lo,hi),strict=True)]
    assert left.keys()==right.keys()
    raw=0
    for i,(X,Y) in enumerate(zip(ends[0][2],ends[1][2],strict=True)):
        for k in X.keys()|Y.keys():
            x,y=X.get(k,zero),Y.get(k,zero)
            assert all(a==ratio[i]*b for a,b in zip(x[1:],y[1:],strict=True)),(i,k,ratio[i],x,y)
            raw+=1
        if i not in left:continue
        for j in (0,1):
            assert left[i][j]==ratio[i]*right[i][j]
            c=3 if j else 2
            for d,r in ((lo,Q(1)),(hi,ratio[i])):
                h=150-4*d if j else d
                assert h*left[i][j]<=c*r
    print('PASS all raw gradients proportional after scaling',raw,'records;',len(left),'moving labels')
    return (lo,hi),ends,ratio
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument('--all',action='store_true')
    modes.add_argument('--affine',metavar='D')
    modes.add_argument('--emit',nargs=3,metavar=('D','P','Q'))
    a=parser.parse_args()
    output=a.affine or a.emit
    with (redirect_stdout(sys.stderr) if output else nullcontext()):
        if output:
            try:d=Q(a.affine if a.affine else a.emit[0])
            except (ValueError,ZeroDivisionError):parser.error('expected rational D')
            subset=[seg for seg in segments if seg[0]<=d<=seg[1]][:1]
            if not subset:parser.error('expected D in [5,28/3]')
        else:subset=segments
        checker=runpy.run_path(str(U/'read-joint89'/'verify.py'))['verify']
        for seg in subset:
            cert=certify(seg)
            lo,hi=cert[0]
            tests=[d]if output else sorted({lo,hi,(lo+hi)/2,*[Q(x)for x in ('6','45/7','7','8','25/3','35/4')if lo<Q(x)<hi]})
            for t in tests:
                doc,axes=arc['build'](t,cert)
                x=arc['decode'](doc,axes)
                test(x,t)
                if output or a.all or t in (lo,hi):checker(doc,axes,*target(t))
        if a.affine:raw=(json.dumps([doc,axes],sort_keys=True,separators=(',',':'))+'\n').encode()
        elif a.emit:
            sec=runpy.run_path(str(U.parent/'constrained'/'section.py'))
            try:p,q=map(sec['vector'],a.emit[1:])
            except argparse.ArgumentTypeError as e:parser.error(str(e))
            vec={(t,l,c,j):tuple(map(Q,v)) for t,l,c,j,*v in axes}
            raw=sec['normalize'](sec['lift'](doc,vec,p,q))
            sec['verify'](raw,p,q,188)
    if output:sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
