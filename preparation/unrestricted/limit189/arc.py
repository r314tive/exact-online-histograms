"""Sharp width 189 arcs, 4 <= d <= 25/3, with a price of 14 on every p-slice.
--all verifies word laws at internal rational d in addition to the two endpoints.
--affine D exports the whole family for d=D, --emit D P Q a single machine.
All tests and solver-free routines use rational arithmetic.
"""
from pathlib import Path
from itertools import permutations
from contextlib import redirect_stdout, nullcontext
from copy import deepcopy
from fractions import Fraction as Q
import argparse, os, sys, json, runpy
if not __debug__:
    raise SystemExit('use python3 -IBS arc.py')
here=Path(__file__).resolve().parent
old=here.parent/'read-joint89'
a=runpy.run_path(str(old/'arc189.py'))
mid=Q(44,9)
segments=[(Q(4),Q(5),'pair-4','pair-5'),(Q(5),Q(25,3),'high-5','high-25_3')]
D={1:170,2:175,3:180,4:185}
I=(1,2,3,4)
J=I[1:]
def target(d):
    return max(9/d-Q(3,2),Q(5,3)/d),3/(150-4*d)
def ratios(ends,lo,hi):
    (L,u),(R,v)=ends
    assert L['layers'][0]==R['layers'][0]
    assert all((l['skip'],l['read'])==(r['skip'],r['read'])
               for l,r in zip(L['layers'][1],R['layers'][1],strict=True))
    A,B=[a['weights'](doc['layers'][1])for doc,_ in ends]
    result={}
    for i,(l,r) in enumerate(zip(L['layers'][2],R['layers'][2],strict=True)):
        assert A[i] and B[i]
        ul={k:z for k,z in u.items()if k[1]==i}
        vr={k:z for k,z in v.items()if k[1]==i}
        if (l,ul)==(r,vr):
            continue
        assert A[i].keys()==B[i].keys(),i
        rr={B[i][k]/w for k,w in A[i].items()}
        assert len(rr)==1,(i,rr)
        result[i]=next(iter(rr))
    assert result.get(186,1)==result.get(188,1)==1
    assert result[D[1]]==hi/lo
    assert all(result[D[j]]==(hi/lo if hi==5 else Q(3,2)) for j in J)
    print('PASS proportional incoming columns for all changed full responses',len(result))
    print('ratios',[(i,str(x)) for i,x in result.items()])
    return result

def bound(ends,rho,lo,hi):
    laws=[a['shown'](u)for _,u in ends]
    (p0,q0),(p1,q1)=map(a['slopes'],laws)
    assert p0.keys()==p1.keys() and q0.keys()==q1.keys()
    for left,right,offset in [(p0,p1,0),(q0,q1,4)]:
        for i in sorted(left):
            r=rho.get(i,Q(1))
            x,y=left[i],right[i]
            if offset:
                n,m,u,v=3,3,150-4*lo,150-4*hi
            elif i==D[1] or lo==5:
                n,m,u,v=Q(5,3),Q(5,3),lo,hi
            else:
                n,m,u,v=Q(3),Q(3,2),lo,hi
            # Homogeneous quadratic A(1-x)^2+B(1-x)x+C x^2.
            A,B,C=n-u*x,r*n+m-v*x-r*u*y,r*(m-v*y)
            assert min(A,B,C)>=0,(i,A,B,C)
            def signs(law):
                return {(c,j,s,t) for (l,c),rr in law.items()if l==i for j,row in rr.items()
                        for s,t in permutations(range(offset,offset+4),2) if row[s]>row[t]}
            assert signs(laws[0])&signs(laws[1])
            print('label',i,'q'if offset else'p',str(x),str(y),'gaps',str(A),str(B),str(C))
    for law,d in zip(laws,(lo,hi),strict=True):
        for j,k in permutations(J,2):
            # One observed histogram with k repeated. No skip can produce this.
            y=a['at'][tuple(sorted([0,0,k]+[t for t in J if t!=j]))]
            v=law[D[1],k][y]
            assert d*(v[j-1]-v[0])==Q(5,3)
            # The W_j event at input 1.
            y=a['at'][tuple([0,0]+[t for t in I if t!=j])]
            v=law[D[j],1][y]
            if hi==5:
                assert d*(v[j-1]-v[k-1])==9-Q(3,2)*d
            else:
                assert (5+Q(3,4)*(d-5))*(v[j-1]-v[k-1])==Q(3,2)
    l,r=laws
    for i in ((167,172,177,182)if hi==5 else (167,)):
        assert q0[i]==3/(150-4*lo) and rho[i]==(150-4*hi)/(150-4*lo)
        for c in range(5):
            x,y=l[i,c],r[i,c]
            for j in x.keys()|y.keys():
                assert all(u==rho[i]*v for u,v in
                           zip(x.get(j,a['zero']),y.get(j,a['zero']),strict=True))
    print('PASS all 66 nonnegative coefficients, 22 common strict signs,')
    print('     6+6 exact p-events and',4 if hi==5 else 1,'exact q-rescalings on',lo,hi)

def data(d,ends,rho,lo,hi):
    assert lo<=d<=hi
    t=(d-lo)/(hi-lo)
    (L,u),(R,v)=ends
    doc=deepcopy(L)
    mix=a['mix']
    for l,r in zip(doc['layers'][1],R['layers'][1],strict=True):
        l['next_skip']=mix(l['next_skip'],r['next_skip'],t)
        l['next_read']=[mix(x,y,t)for x,y in zip(l['next_read'],r['next_read'],strict=True)]
    for i,z in rho.items():
        l,r=doc['layers'][2][i],R['layers'][2][i]
        l['skip']=mix(l['skip'],r['skip'],t,z)
        l['read']=[mix(x,y,t,z)for x,y in zip(l['read'],r['read'],strict=True)]
    axes={}
    for k in u.keys()|v.keys():
        z=tuple(a['blend'](x,y,t,rho.get(k[1],Q(1)))
                for x,y in zip(u.get(k,a['zero']),v.get(k,a['zero']),strict=True))
        if any(z):axes[k]=z
    if d==lo:assert (doc,axes)==ends[0]
    if d==hi:assert (doc,axes)==ends[1]
    return doc,axes

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true')
    mode.add_argument('--emit',nargs=3,metavar=('D','P','Q'))
    mode.add_argument('--affine',metavar='D')
    arg=parser.parse_args()
    output=arg.emit or arg.affine
    with (redirect_stdout(sys.stderr)if output else nullcontext()):
        if output:
            try:d=Q(arg.emit[0] if arg.emit else arg.affine)
            except (ValueError,ZeroDivisionError):parser.error('expected rational D')
            if not 4<=d<=Q(25,3):parser.error('expected 4 <= D <= 25/3')
        checker=runpy.run_path(str(old/'verify.py'))['verify']
        for lo,hi,left,right in segments:
            if output and not lo<=d<=hi:continue
            ends=[a['load'](str(here/name))for name in (left,right)]
            rho=ratios(ends,lo,hi)
            a['common_minima'](ends)
            bound(ends,rho,lo,hi)
            if output:
                tests=[d]
            elif hi==5:
                tests=[lo,Q(9,2),Q(19,4),mid-Q(1,1000),mid,mid+Q(1,1000),Q(99,20),hi]
            else:
                tests=[lo,Q(5001,1000),Q(50,9),Q(6),Q(15,2),Q(8),hi]
            for d in tests:
                doc,axes=data(d,ends,rho,lo,hi)
                p,q=a['slopes'](a['shown'](axes))
                assert (max(p.values()),max(q.values()))==target(d)
                print('PASS d Lp Lq L',d,*target(d),max(p.values()))
                if arg.all or output or d in (lo,hi):
                    checker(doc,a['serial'](axes),*target(d))
            if output:break
        if arg.emit:
            sec=runpy.run_path(str(here.parents[1]/'constrained/section.py'))
            try:p,q=map(sec['vector'],arg.emit[1:])
            except argparse.ArgumentTypeError as e:parser.error(str(e))
            raw=sec['normalize'](sec['lift'](doc,axes,p,q))
            sec['verify'](raw,p,q,189)
        elif arg.affine:
            raw=(json.dumps([doc,a['serial'](axes)],sort_keys=True,separators=(',',':'))+'\n').encode()
    if output:sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
