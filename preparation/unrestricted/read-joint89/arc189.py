"""Sharp width 189 curve, 4 <= d <= 9/2.
No optimizer. Two affine endpoint certificates. See the sensitivity paper.
--emit D P Q writes a checked standalone JSON. The syntax for P and Q
is a list of four nonnegative fractions separated by commas.
--affine D writes a JSON pair [machine, axes] for every p and q.
"""
from pathlib import Path
from itertools import product, permutations, combinations_with_replacement
from collections import defaultdict, Counter
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
from contextlib import redirect_stdout, nullcontext
import argparse, os, sys, json, runpy
if not __debug__:
    raise SystemExit('use python3 -IBS arc189.py')
here=Path(__file__).resolve().parent
letters=range(5)
Y=list(combinations_with_replacement(letters,5))
V=list(combinations_with_replacement(letters,4))
at={y:i for i,y in enumerate(Y)}
corners=list(product(range(4),repeat=2))
zero=(Q(),)*8
lo,hi=Q(4),Q(9,2)

def load(name):
    def read(suffix):
        path=here/(name+suffix+'.json')
        raw=path.read_bytes()
        print(sha256(raw).hexdigest(),path.name)
        def unique(pairs):
            obj=dict(pairs)
            assert len(obj)==len(pairs)
            return obj
        return json.loads(raw,object_pairs_hook=unique)
    doc=read('')
    assert list(map(len,doc['layers']))==[126,179,189]
    axes={}
    for t,i,c,y,*entries in read('-axes'):
        key=t,i,c,y
        assert t==1 and key not in axes and len(entries)==8
        assert 0<=i<189 and -1<=c<5 and 0<=y<126
        a=tuple(map(Q,entries))
        assert not sum(a[:4]) and not sum(a[4:]) and any(a)
        axes[key]=a
    return doc,axes

def weights(mid):
    result=[{}for _ in range(189)]
    for s,row in enumerate(mid):
        for c,rr in enumerate([row['next_skip'],*row['next_read']],-1):
            for name,w in rr.items():
                assert Q(w)>0
                result[int(name)][s,c]=Q(w)
    return result

def ratios(ends):
    (L,u),(R,v)=ends
    assert L['layers'][0]==R['layers'][0]
    assert all((a['skip'],a['read'])==(b['skip'],b['read'])
               for a,b in zip(L['layers'][1],R['layers'][1],strict=True))
    a,b=weights(L['layers'][1]),weights(R['layers'][1])
    result={}
    for i,(l,r) in enumerate(zip(L['layers'][2],R['layers'][2],strict=True)):
        assert a[i] and b[i]
        ul={k:z for k,z in u.items()if k[1]==i}
        vr={k:z for k,z in v.items()if k[1]==i}
        if (l,ul)==(r,vr):
            continue
        assert a[i].keys()==b[i].keys()
        rr={b[i][k]/w for k,w in a[i].items()}
        assert len(rr)==1
        result[i]=next(iter(rr))
    assert set(result)<=set(range(166,186))
    assert all(l in result for l in (170,175,180,185,172,177,182))
    print('PASS incoming weight ratios',[(i,str(x)) for i,x in result.items()])
    print('PASS labels 186,188 retain their complete endpoint responses')
    return result

def common_minima(ends):
    # A full check of all 32 corners with a single minimizing input for
    # every (label,old part). Comparing affine minima uses separate p and q.
    def readpair(doc,u):
        out={}
        for i,row in enumerate(doc['layers'][2]):
            for c,rr in enumerate(row['read']):
                for y,x in rr.items():
                    key=i,c,int(y)
                    out[key]=(Q(x),u.get((1,*key),zero))
        assert all(c<0 or (i,c,y) in out for _,i,c,y in u)
        return out
    raw=[readpair(*e)for e in ends]
    def smaller(x,y):
        a,b=x
        c,d=y
        dif=[t-s for s,t in zip(b,d,strict=True)]
        return c-a+min(dif[:4])+min(dif[4:])>=0
    count=0
    for v in V:
        yy=[at[tuple(sorted(v+(c,)))]for c in letters]
        for i in range(189):
            cols=[[r.get((i,c,y),(Q(),zero))for c,y in enumerate(yy)]for r in raw]
            if cols[0]==cols[1] and not any(any(a)for _,a in cols[0]):
                count+=1
                continue
            c=min(letters,key=lambda c:cols[0][c][0]+cols[1][c][0])
            assert all(smaller(row[c],e)for row in cols for e in row),(i,v)
            count+=1
    assert count==13230
    print('PASS common preparation minimizer on both endpoints x 16 corners for',count,'pairs')

def shown(axes):
    # Sum S and the matching complete read before taking TV.
    z=defaultdict(lambda:defaultdict(lambda:[Q()]*8))
    for (t,i,c,y),r in axes.items():
        assert t==1
        for b in (letters if c<0 else (c,)):
            for k,x in enumerate(r):
                z[i,b][y][k]+=x
    return z

def slopes(z):
    p,q=Counter(),Counter()
    for (i,c),rows in z.items():
        assert all(sum(a[j]for a in rows.values())==0 for j in range(8))
        for k,r in [(0,p),(4,q)]:
            x=max(sum(abs(a[s+k]-a[t+k])for a in rows.values())/2
                  for s,t in permutations(range(4),2))
            if x:r[i]=max(r[i],x)
    assert len(p)==14 and len(q)==8 and p.keys().isdisjoint(q)
    return p,q

def bounds(ends,ratios):
    laws=[shown(a)for _,a in ends]
    (p0,q0),(p1,q1)=map(slopes,laws)
    assert p0.keys()==p1.keys() and q0.keys()==q1.keys()
    # Coefficients in a^2, a*b, b^2 after multiplying by positive
    # denominators. Here a=1-theta, b=theta.
    for left,right,N0,N1,D0,D1,offset in [
        (p0,p1,Q(3),Q(9,4),lo,hi,0),
        (q0,q1,Q(3),Q(3),Q(134),Q(132),4)]:
        for i in sorted(left):
            r=ratios.get(i,Q(1))
            x,y=left[i],right[i]
            polynomial=(N0-D0*x,N0*r+N1-D0*r*y-D1*x,r*(N1-D1*y))
            assert min(polynomial)>=0,(i,polynomial)
            # One strictly changing observed coordinate on both endpoints.
            def increments(z):
                return {(c,j,s,t):a[s+offset]-a[t+offset]
                     for (l,c),rr in z.items()if l==i for j,a in rr.items()
                     for s,t in permutations(range(4),2) if a[s+offset]>a[t+offset]}
            first,last=map(increments,laws)
            assert first.keys() & last.keys()
            print('label',i,'pq'[offset//4],str(x),str(y),'ratio',str(r),
                  'gaps',*(str(z)for z in polynomial))
    for i in (175,180,185):
        j=2+(i-175)//5
        target=at[tuple([0,0]+[k for k in range(1,5)if k!=j])]
        for z,lp in zip(laws,(Q(3,4),Q(1,2)),strict=True):
            a=z[i,1][target]
            for k in {2,3,4}-{j}:
                assert a[j-1]-a[k-1]==lp
        assert ratios[i]==hi/lo
    for i in (172,177,182):
        assert q0[i]==Q(3,134) and ratios[i]==Q(132,134)
        for c in letters:
            a,b=[z[i,c]for z in laws]
            for j in a.keys()|b.keys():
                assert all(x==ratios[i]*y for x,y in zip(a.get(j,zero),b.get(j,zero),strict=True))
    print('PASS all 66 nonnegative coefficients, 22 noncancelling labels,')
    print('     6 exact p-events and 3 exact q-columns throughout [4,9/2]')

def blend(x,y,f,r=Q(1)):
    return ((1-f)*x+f*r*y)/((1-f)+f*r)
def mix(a,b,f,r=Q(1)):
    result={}
    for key in a.keys()|b.keys():
        x=blend(Q(a.get(key,0)),Q(b.get(key,0)),f,r)
        assert x>=0
        if x:result[key]=str(x)
    return result

def data(d,ends,ratios):
    assert lo<=d<=hi
    f=(d-lo)/(hi-lo)
    (L,u),(R,v)=ends
    doc=deepcopy(L)
    for a,b in zip(doc['layers'][1],R['layers'][1],strict=True):
        a['next_skip']=mix(a['next_skip'],b['next_skip'],f)
        a['next_read']=[mix(x,y,f)for x,y in zip(a['next_read'],b['next_read'],strict=True)]
    for i,r in ratios.items():
        a,b=doc['layers'][2][i],R['layers'][2][i]
        a['skip']=mix(a['skip'],b['skip'],f,r)
        a['read']=[mix(x,y,f,r)for x,y in zip(a['read'],b['read'],strict=True)]
    axes={}
    for key in u.keys()|v.keys():
        a=tuple(blend(x,y,f,ratios.get(key[1],Q(1)))
                for x,y in zip(u.get(key,zero),v.get(key,zero),strict=True))
        if any(a):axes[key]=a
    if d==lo:assert (doc,axes)==ends[0]
    if d==hi:assert (doc,axes)==ends[1]
    return doc,axes

def target(d):
    return 9/d-Q(3,2),3/(150-4*d)
def serial(axes):
    return [[*k,*map(str,v)]for k,v in sorted(axes.items())]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true',help='check full word laws at internal rational values')
    mode.add_argument('--emit',nargs=3,metavar=('D','P','Q'))
    mode.add_argument('--affine',metavar='D')
    arg=parser.parse_args()
    output=arg.emit or arg.affine
    with (redirect_stdout(sys.stderr)if output else nullcontext()):
        ends=[load(name)for name in ('left189','half189')]
        ratios0=ratios(ends)
        common_minima(ends)
        bounds(ends,ratios0)
        if output:
            try:d=Q(arg.emit[0] if arg.emit else arg.affine)
            except (ValueError,ZeroDivisionError):parser.error('expected rational D')
            if not lo<=d<=hi:parser.error('expected 4 <= D <= 9/2')
            tests=[d]
        else:
            tests=[lo,Q(401,100),Q(25,6),Q(17,4),Q(13,3),Q(449,100),hi]
        checker=runpy.run_path(str(here/'verify.py'))['verify']
        for d in tests:
            doc,axes=data(d,ends,ratios0)
            p,q=slopes(shown(axes))
            assert (max(p.values()),max(q.values()))==target(d)
            print('PASS d Lp Lq L',d,*target(d),max(p.values()))
            if arg.all or output or d in (lo,hi):
                checker(doc,serial(axes),*target(d))
        if arg.emit:
            sec=runpy.run_path(str(here.parents[1]/'constrained/section.py'))
            try:p,q=map(sec['vector'],arg.emit[1:])
            except argparse.ArgumentTypeError as e:parser.error(str(e))
            raw=sec['normalize'](sec['lift'](doc,axes,p,q))
            sec['verify'](raw,p,q,189)
        elif arg.affine:
            raw=(json.dumps([doc,serial(axes)],sort_keys=True,separators=(',',':'))+'\n').encode()
    if output:sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
