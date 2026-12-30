"""One-table exact construction for 13 <= d <= 1037/72 at width 189.
Reads ../beta19/end.json.gz, or two.json.gz with --two. Use python3 -IBS transfer.py --d 105/8.
With --B b, solve for d using Lq=b. Emits [document,axes] on stdout.
--q3 switches from the symmetric plateau change to h=(B-B0)*q3 as in products.py.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys,os,gzip,json,argparse
from itertools import combinations_with_replacement
from collections import Counter
if not __debug__:raise SystemExit('use python3 -IBS')
wd=Path(__file__).parent.resolve()
A=tuple(range(5));I=A[1:]
Y=list(combinations_with_replacement(A,5));index={y:t for t,y in enumerate(Y)}
H=Q(161,12);R=Q(1037,72);M=Q(289,12)
B0=Q(9,289);B1=Q(54,1663)
Z=Q(17,122)
W=Q(2339,288);N=Q(1525,288)
assert W+N==H and M==Q(75,2)-H
cap=lambda d:Q(3)/(150-4*d)
assert B0==cap(H) and B1==cap(R)
def unique(pairs):
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
def load(name='end'):
    p=(wd if name=='two'else wd.parent/'beta19')/(name+'.json.gz')
    return json.loads(gzip.decompress(p.read_bytes()),object_pairs_hook=unique)
def encode(obj):
    return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
def V(i,j):return (0,0,*(b for b in I if b not in (i,j)))
def add(v,c):return index[tuple(sorted((*v,c)))]
# The coefficients of the change in z. At p=e_u each row has zero sum.
def rates(u):
    p2,p3,p4=(Q(u==v)for v in [2,3,4])
    x=p2/3
    r={(1,2):p3+p4,(1,3):-p4,(1,4):-p3,
       (2,1):-2*x-p3-p4,(2,3):x+p4,(2,4):x+p3,
       (3,1):p4,(3,2):-p4,(3,4):0,
       (4,1):p3,(4,2):-p3,(4,3):0}
    h=Counter({(2,1):2*x,(2,3):-x,(2,4):-x})
    for i in I:
        assert sum(r[i,j]for j in I if j!=i)==sum(h[i,j]for j in I if j!=i)==0
        for j in I:
            if j!=i:assert r[i,j]+h[i,j]==-r[j,i]-h[j,i]
    return r,h
def shape(d):
    assert Q(13)<=d<=R
    a=min(H,d)
    n=5*(a+12)/24
    w=a-n
    z=Q(5,2)-60/(a+12)
    l=5/(a+12)
    B=cap(d)
    return a,z,w,n,l,B
def build(d,*,anchor_only=False,two=False,q3=False):
    a,z,w,n,l,B=shape(Q(d))
    doc,axes=load('two'if two else 'end')
    first,mid,last=doc['layers']
    vec={(s,c,y):list(map(Q,v)) for _,s,c,y,*v in axes}
    assert len(vec)==len(axes)
    def row(s,c):return last[s]['read'][c]if c>=0 else last[s]['skip']
    def revise(s,c,y,den=Q(1),off=Q(0),scale=Q(1),delta=()):
        # Reconstruct the centre and the centred directions after a
        # rescaling, a constant shift and/or the given eight additive entries.
        r=row(s,c)
        value=Q(r.get(str(y),0))*scale+off
        v=[scale*x for x in vec.get((s,c,y),[Q(0)]*8)]
        if delta:
            assert len(delta)==8
            for k in (0,4):
                t=sum(delta[k:k+4],Q())/4
                value+=t
                for h in range(k,k+4):v[h]+=delta[h]-t
        assert value+min(v[:4])+min(v[4:])>=0
        if value:r[str(y)]=str(value/den)
        else:r.pop(str(y),None)
        if any(v):vec[s,c,y]=[x/den for x in v]
        else:vec.pop((s,c,y),None)
    def tune(s,v,delta):
        if not any(delta):return
        for c in A:revise(s,c,add(v,c),delta=delta)
    # First make the required fixed-weight anchor from end alone.
    if z!=Z:
        T=Counter()
        for u in I:
            r,h=rates(u)
            for (i,j),q in r.items():
                v=V(i,j)
                k=161+5*i
                T[k,v,u]=-(q+h[i,j])/24
                T[k+3,v,u]=q/Q(45)
                T[k+4,v,u]=q/{1:Q(12),2:W,3:H,4:H}[i]
                if i==2:
                    T[173,v,u]=-h[i,j]/45
                    T[186,v,u]=h[i,j]/N
        for s,v in sorted({(s,v)for s,v,_ in T}):
            tune(s,v,[(z-Z)*T[s,v,u]for u in I]+[Q()]*4)
    if not anchor_only and a<H:
        delta=H-a
        assert W-w==19*delta/24 and N-n==5*delta/24
        U2=(0,1,3,4)
        law={(c,add(U2,c)):1 for c in A}
        sk3={(-1,21):1};sk4={(-1,20):1}
        assert Y[21]==(0,0,1,2,4) and Y[20]==(0,0,1,2,3)
        # Reweight donors and recipients in one pass. Each map records
        # (initial weight, final weight, pure part). E2 receives both U2 transfers.
        changes={175:(W,w,law),186:(N,n,law),172:(M,M+delta,law),
                 180:(H,a,sk3),177:(M,M+delta,sk3),
                 185:(H,a,sk4),182:(M,M+delta,sk4)}
        for s,(m0,m1,part) in changes.items():
            support=set(part)|{(c,int(y))for c in (-1,*A)for y in row(s,c)}
            for c,y in support:
                revise(s,c,y,den=m1,off=(m1-m0)*part.get((c,y),0),scale=m0)
        def change(s,c,weights):
            r=mid[s]['next_read'][c]if c>=0 else mid[s]['next_skip']
            assert sum(weights.values())==0
            scale=Q(123,2)if c==0 else Q(69)
            for u,x in weights.items():
                val=Q(r.get(str(u),0))+x/scale
                assert val>0
                r[str(u)]=str(val)
        change(33,0,{175:w-W,186:n-N,172:delta})
        change(34,-1,{186:n-N,137:N-n})
        for i,k,s,e,y,t in [(2,33,175,172,137,W-w),(3,26,180,177,21,delta),(4,20,185,182,20,delta)]:
            if i!=2:change(k,0,{s:-delta,e:delta})
            for b in I:
                if b!=i:change(k+1,b,{s:-t,y:t})
    if B>B0:
        # The default uses q3-q4. The option q3 reproduces the uncentred shift.
        for s,v in [(177,1),(178,-M/45),(182,-1),(183,M/45)]:
            for j,sign in [(1,1),(2,-1)]:
                x=(B-B0)*v*sign/2
                tune(s,(0,0,0,j),[Q()]*6+([2*x,Q()]if q3 else [x,-x]))
    return [doc,[[1,*k,*map(str,v)]for k,v in sorted(vec.items())]]
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--two',action='store_true',help='Use the alternate endpoint with Y12=0')
    a.add_argument('--q3',action='store_true',help='Use the q3-only tilt of stop-seven/products.py')
    mode=a.add_mutually_exclusive_group(required=True)
    mode.add_argument('--d',type=Q)
    mode.add_argument('--B',type=Q)
    args=a.parse_args()
    if args.B is not None and not cap(Q(13))<=args.B<=B1:a.error('B must lie in [3/98,54/1663]')
    d=args.d if args.B is None else Q(75,2)-Q(3,4)/args.B
    if not Q(13)<=d<=R:a.error('d must lie in [13,1037/72]')
    sys.stdout.buffer.write(encode(build(d,two=args.two,q3=args.q3)))
