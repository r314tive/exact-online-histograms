"""Third arc and plateau kernel for complete.py. Use products.py for the full frontier."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,combinations,combinations_with_replacement
from contextlib import redirect_stdout
from collections import Counter
from copy import deepcopy
from math import prod
import runpy, os, sys, json, gzip, argparse
if not __debug__:raise SystemExit('use python3 -IBS')
U=Path(__file__).resolve().parents[1]
s=runpy.run_path(str(U/'shorter-q/choose.py'))
field=s['continuation']
ff=field['arc']
sec=s['sec']
sqrt=field['sqrt']
cap=field['cap']
from_D=field['from_D']
D0=Q(41,4)
d0=from_D(D0)
Dc=(74+2*sqrt(901))/13
dc=(1108-8*sqrt(901))/65
d5=21*Dc/16
d2=4*Dc/3
B0,Bc,B5,B2=map(cap,(d0,dc,d5,d2))
limit=cap(17*Dc/12)
special={'Bc':Bc,'B5':B5,'B2':B2,'Bp':limit}
vertices=s['vertices']
quarter=s['quarter']
axis=tuple(combinations_with_replacement(range(5),5))
def key(i,c):
    return str(axis.index(tuple(sorted((0,0,0,i,c)))))
assert from_D(Dc)==dc and 4*Dc+5*dc==108
assert 13*Dc**2-148*Dc+144==0 and 2/Dc==(37-sqrt(901))/36
assert d0==Q(1271,100) and B0<Bc<B5<B2
def scales(x):
    d=from_D(x)
    w=(135+d-4*x)/6
    H=x*(x-4)**2*w
    C=(x-4)*H
    Z=(x-4)*C
    R=(4*x-d)/3
    F=(2*x+d)/3
    m={170:R,167:45-x-R,168:Q(75,2)-x,
       175:F,172:Q(75,2)-F,180:d,185:d,177:Q(75,2)-d,182:Q(75,2)-d}
    vec={i:(H if i>=186 else C*m.get(i,1))for i in range(166,188)}
    assert Z>0 and min(vec.values())>0
    return Z,vec
nodes=field['grid'](D0,Q(10310255,10**6),8)
assert nodes[-1]<Dc
def load(stem):
    src=U/'beyond-t'/('six-'+stem+'.json.gz')
    return json.loads(gzip.decompress(src.read_bytes()),object_pairs_hook=field['unique'])
@lru_cache(maxsize=1)
def samples():
    tables=tuple(ff['decode'](*load(str(i)))for i in range(9))
    def fixed(doc):
        a,b,c=doc['layers']
        return a,[(r['read'],r['skip'])for r in b],c[:166]
    assert all(fixed(doc)==fixed(tables[0][0])for doc,col,law in tables)
    return tables
def combine(D):
    # Lagrange on cleared coordinate polynomials, with per-label weights.
    assert D>=D0 and 13*D**2-148*D+144<=0
    S=scales(D)
    S0=tuple(map(scales,nodes))
    def weights(i=None):
        def unit(s):return s[0] if i is None else s[1][i]
        return field['weights'](nodes,D,[unit(s)for s in S0],unit(S))
    dot=field['dot']
    w=weights()
    data=samples()
    doc=deepcopy(data[0][0])
    _,mid,last=doc['layers']
    for row in mid:
        row.update(next_skip={},next_read=[{}for _ in range(5)])
    axes=[]
    for i in range(188):
        cols=[col[i]for _,col,_ in data]
        for j,c in sorted(set().union(*cols)):
            p=dot(w,[col.get((j,c),Q())for col in cols])
            assert 0<=p<=1
            if p:
                target=mid[j]['next_skip']if c<0 else mid[j]['next_read'][c]
                target[str(i)]=str(p)
        if i<166:continue
        row=last[i]={'skip':{},'read':[{}for _ in range(5)]}
        v=weights(i)
        laws=[law[i]for _,_,law in data]
        for c,h in sorted(set().union(*laws)):
            values=[law.get((c,h),ff['zero'])for law in laws]
            p,*a=(dot(v,t)for t in zip(*values,strict=True))
            assert not sum(a[:4])and not sum(a[4:])
            assert p+min(a[:4])+min(a[4:])>=0 and p+max(a[:4])+max(a[4:])<=1
            if p:
                target=row['skip']if c<0 else row['read'][c]
                target[str(h)]=str(p)
            if any(a):axes.append([1,i,c,h,*map(str,a)])
    if D in nodes:assert ff['decode'](doc,axes)==data[nodes.index(D)]
    if D==Dc:
        old,ref=load('endpoint')
        assert old==doc and sorted(ref)==sorted(axes)
    return doc,axes
M=Q(75,2)-dc
direction={177:Q(1),178:-M/45,182:Q(-1),183:M/45}
clip=Q(1,100)
def check_motion(doc,axes,t,unit_rate=Bc):
    num=lambda z:field['parse'](z,getattr(unit_rate,'m',901))
    assert t.keys()==direction.keys() and max(map(abs,t.values()))==1
    old,mid,last=doc['layers']
    terms={(i,c,str(h)):tuple(map(num,v)) for a,i,c,h,*v in axes}
    assert len(terms)==len(axes)
    for i in t:
        for c,h in product(range(5),(1,2)):
            row=last[i]['read'][c]
            p=num(row[key(h,c)])
            v=terms.get((i,c,key(h,c)),(Q(),)*8)
            assert not any(v[:4])
            assert p+min(v[4:])>=Q(1,18)>clip
    # Propagate the direction through both incoming transitions at every word.
    g={}
    for b in range(5):
        row=[]
        for z in mid:
            row.append(sum((v*num(d.get(str(i),0))for d in (z['next_skip'],z['next_read'][b])
                            for i,v in t.items()),Q()))
        g[b]={i for i,v in enumerate(row)if v}
        for z in old:
            for a in range(5):
                assert sum(Q(v)*row[int(j)]for d in (z['next_skip'],z['next_read'][a])for j,v in d.items())==0
    assert g=={0:{20,21,26,27},1:set(),2:set(),3:set(),4:set()}
    # Label 177, last letter 2, motion from e1 to e3. Read and skip are added.
    i,c=177,2
    delta={}
    for k,j in [(-1,last[i]['skip']),(c,last[i]['read'][c])]:
        for h in j:
            v=terms.get((i,k,h),(Q(),)*8)
            delta[h]=delta.get(h,0)+v[6]-v[4]
    assert delta[key(1,c)]>=0 and delta[key(2,c)]<=0
    assert sum(max(x,Q())for x in delta.values())==unit_rate
    return True

@lru_cache(maxsize=3)
def build(D):
    doc,axes=combine(D)
    if D==Dc:check_motion(doc,axes,direction)
    return field['apply'](doc,axes,getattr(D,'m',0))
def tilted(B):
    base=build(Dc)
    assert B>=Bc
    def use(p,q):
        doc=base(p,q)
        h=min(clip,(B-Bc)*q[2])
        for i,v in direction.items():
            for c,row in enumerate(doc['layers'][2][i]['read']):
                for j,sign in ((1,1),(2,-1)):
                    k=key(j,c)
                    x=base.num(row[k])+v*sign*h
                    assert 0<x<1
                    row[k]=str(x)
        return doc
    use.radicand=901
    use.num=base.num
    return use
def choose(B,exact=False,witness=False):
    if B<B0:raise ValueError('use shorter-q/choose.py below 75/2479')
    if B>limit and not witness:raise ValueError('outside proof range, use --witness for an upper bound')
    if B>=Bc:
        b=B if exact else Bc
        return ('constant'if b==Bc else 'tilt'),(2/Dc,b,max(2/Dc,b)),(build(Dc)if b==Bc else tilted(b))
    d=Q(75,2)-Q(3,4)/B
    n,m=d.numerator,d.denominator
    w=n+64*m
    D=(w+sqrt(w*w-112*n*m))/(14*m)
    assert D>=D0 and 13*D**2-148*D+144<0 and from_D(D)==d
    return 'six',(2/D,B,2/D),build(D)
def exercise(B,exact=False,full=False,witness=False):
    name,costs,use=choose(B,exact,witness)
    x,y,z=costs
    assert y<=B and (not exact or y==B)and max(x,y)==z
    ref=None
    n=0
    def read(p,q):
        nonlocal n,ref
        result=use(p,q)
        if ref is None:ref=result['layers'][:2]
        assert result['layers'][:2]==ref
        if full:s['rad']['verify'](sec['normalize'](result),p,q,188,use.radicand)
        n+=1
        return result['layers'][2]
    def distance(a,b):return s['distance'](a,b,use.num)
    corners={(i,j):read(vertices[i],vertices[j])for i,j in product(range(4),repeat=2)}
    P,Qa=Counter(),Counter()
    for i,j in combinations(range(4),2):
        for k in range(4):
            P|=Counter(distance(corners[i,k],corners[j,k]))
            Qa|=Counter(distance(corners[k,i],corners[k,j]))
    if name=='tilt':
        u=Q(1) if y-Bc<=clip else clip/y
        assert u>0
        ratios=distance(read(vertices[0],(1-u,Q(),u,Q())),corners[0,0])
        assert ratios[177]==u*y
        for i,r in ratios.items():Qa[i]=max(Qa[i],r/u)
    assert len(P)==14 and len(Qa)==8 and P.keys().isdisjoint(Qa.keys())
    assert max(P.values())==x and max(Qa.values())==y and max((P+Qa).values())==z
    p=tuple(Q(i,17)for i in (0,2,4,11))
    q=tuple(Q(i,13)for i in (1,1,6,5))
    a=read(p,q)
    b=read(quarter,quarter)
    for i,v in distance(a,b).items():
        dp,dq=(sum(max(Q(),u-w)for u,w in zip(vv,quarter))for vv in (p,q))
        assert i in P or i in Qa
        assert v<=P[i]*dp+Qa[i]*dq<=z*max(dp,dq)
    print('PASS six',B,exact,name,'Lp Lq L',*costs,'price 14+8','profiles',n,'decodes',n if full else 0,flush=True)
def cases():
    floor=10**30
    def below(a):
        l,r=0,floor
        while r>l+1:
            m=(l+r)//2
            if Q(m,floor)<a:l=m
            else:r=m
        return Q(l,floor)
    for b in (B0,cap(from_D(Q(10253,1000))),cap(Q(13)),cap(Q(108817,8150)),below(Bc),Bc):
        yield b,True
    for b in (below(Bc)+Q(1,floor),Q(1,32),B5,B2,Q(1,22),Q(1,2),Q(10**20)):
        yield b,True
        if b in (B5,Q(1,2)):yield b,False
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--all',action='store_true',help='check exact laws for all test points')
    mode.add_argument('--emit',nargs=3,metavar=('B','P','Q'))
    parser.add_argument('--exact',action='store_true')
    parser.add_argument('--witness',action='store_true')
    arg=parser.parse_args()
    if not arg.emit:
        if arg.exact or arg.witness:parser.error('expected --emit')
        for b,exact in cases():exercise(b,exact,arg.all,b>limit)
        return
    b,p,q=arg.emit
    try:
        B=special[b]if b in special else Q(b)
        p,q=map(sec['vector'],(p,q))
        with redirect_stdout(sys.stderr):
            name,costs,use=choose(B,arg.exact,arg.witness)
            raw=sec['normalize'](use(p,q))
            s['rad']['verify'](raw,p,q,188,use.radicand)
            print('radicand',use.radicand)
            print('PASS select 188',B,name,'Lp Lq L',*costs,'witness' if B>limit else 'in range')
    except (ValueError,ZeroDivisionError,argparse.ArgumentTypeError)as e:parser.error(str(e))
    sys.stdout.buffer.write(raw)
if __name__=='__main__':main()
