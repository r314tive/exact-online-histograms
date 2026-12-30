"""Realize the signed sixteen on the 188-state cap. Standard library only.

With no arguments check the whole coefficient box and the interpolation.
Use --emit p q with four comma-separated rational numbers per point
for a single machine in the published three-layer format.
"""
import gzip,sys,json,runpy,copy
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from hashlib import sha256
from collections import Counter
if not __debug__: raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
reader=runpy.run_path(str(here/'integer.py'))
verify,save,unique=(reader[k] for k in ('verify','save','unique'))
A=tuple(range(5))
P=tuple(tuple(Q(i==j) for i in range(4)) for j in range(4))
centre=(Q(1,4),)*4
labels={177:324,178:-540,182:-324,183:540}
eta=Q(1,20)
L=32768
b0=Q(9,212)
def load(name,h):
    raw=(here/name).read_bytes()
    assert sha256(raw).hexdigest()==h
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw,object_pairs_hook=unique)
source=load('machine179.json','954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0')
table,axes=load('cap.json.gz','f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702')
assert source['layers'][0]==table['layers'][0]
assert [len(z) for z in source['layers']]==[126,179,176]
assert [len(z) for z in table['layers']]==[126,179,188]
columns={}
for t,l,c,j,*vals in axes:
    assert t==1 and 0<=l<188 and c in (-1,*A) and 0<=j<126
    v=tuple(map(Q,vals))
    assert len(v)==8 and any(v) and sum(v[:4])==sum(v[4:])==0
    assert (l,c,j) not in columns
    columns[l,c,j]=v
assert len(columns)==334
Y=list(combinations_with_replacement(A,5))
def out(a,b):
    return Y.index(tuple(sorted((0,0,0,a,b))))
def inc(d,l,c,y,z):
    row=d['layers'][2][l]
    r=row['skip'] if c==-1 else row['read'][c]
    v=Q(r.get(str(y),0))+z
    assert 0<=v<=1,(l,c,y,v)
    if v:r[str(y)]=str(v)
    else:r.pop(str(y),None)
def point(t):
    return len(t)==4 and min(t)>=0 and sum(t)==1
def model(p,q,x,y):
    # x and y are initially independent parameters, including every endpoint.
    assert point(p) and point(q) and max(abs(x),abs(y))<=1
    d=copy.deepcopy(table)
    for (l,c,j),v in columns.items():
        inc(d,l,c,j,sum(a*b for a,b in zip(p+q,v,strict=True)))
    for l,w in labels.items():
        for c in A:
            inc(d,l,c,out(1,c),(-1+eta*x)/w)
            inc(d,l,c,out(2,c),eta*y/w)
        inc(d,l,-1,out(1,2),(1-eta*(x+y))/w)
    return d

def functions(q):
    assert point(q)
    x,y,z=(16*t-3 for t in q[:3])
    h=x*y*(1+y)+y*z*(1+z)+z*x*(1+x)+2*x*y*z
    return tuple(v/L for v in (x**3-x,y**3-y,z**3-z,h))
def hidden(p,q):
    f,g,h,k=functions(q)
    return p[1]*f+p[3]*g,p[1]*h+p[3]*k
def machine(p,q):return model(p,q,*hidden(p,q))
def flatten(doc):
    return {(l,c,int(k)):Q(v) for l,row in enumerate(doc['layers'][2])
            for c,t in zip((-1,*A),(row['skip'],*row['read'])) for k,v in t.items()}
def observe(delta):
    a=Counter()
    for (l,c,j),x in delta.items():
        for i in A if c<0 else (c,):a[l,i,j]+=x
    return {k:v for k,v in a.items() if v}
def variation(data):
    sums=Counter()
    for (l,c,j),v in data.items():sums[l,c]+=abs(v)/2
    return {l:max(sums[l,c] for c in A) for l,c in sums}
def gap(a,b):
    return {k:a.get(k,0)-b.get(k,0) for k in a.keys()|b.keys() if a.get(k,0)!=b.get(k,0)}
def slopes():
    # The unperturbed response is affine separately and jointly in p and q.
    dp,dq=Counter(),Counter()
    for i,j in combinations(range(4),2):
        for result,off in ((dp,0),(dq,4)):
            v=variation(observe({k:a[i+off]-a[j+off] for k,a in columns.items()}))
            for l,x in v.items():result[l]=max(result[l],x)
    assert max(dp.values())==dp[170]==Q(1,7)
    assert max(dq.values())==dq[167]==b0
    assert max(dp[l]+dq[l] for l in dp.keys()|dq.keys())==Q(1,7)
    assert not (labels.keys()&dp.keys()) and max(dq[l] for l in labels)==Q(1,36)
    assert len(dp)==14 and len(dq)==8 and dp.keys()&dq.keys()=={168}
    assert len(dp.keys()|dq.keys())==21 and labels.keys()<=dq.keys()
    # Box [-3,13]^3. Two times the largest partial bounds the TV Lipschitz constant.
    assert max(13**3+13,3*13**2*14+2*13**3)<L
    assert 32*max(3*13**2+1, 13*14+13*27+2*13**2)<L
    assert max(dq[l]+6*eta/abs(w) for l,w in labels.items())<b0
    assert 4*eta/min(map(abs,labels.values()))<Q(1,7)
    print('PASS 14 old p movers',sorted(dp),'q movers',sorted(dq),'four new p movers',sorted(labels))
    print('PASS slopes',dp[170],dq[167],Q(1,7),'price on, off, product',14,18,21)
def stencils():
    anchor=observe(flatten(model(centre,centre,Q(),Q())))
    for a,b in product((-1,1),repeat=2):
        delta=gap(observe(flatten(model(centre,centre,Q(a),Q(b)))),anchor)
        assert {k[0] for k in delta}==labels.keys()
        for l,w in labels.items():
            assert delta[l,0,out(1,0)]==eta*a/w
            assert delta[l,0,out(2,0)]==eta*b/w
            assert delta.get((l,0,out(1,2)),0)==-eta*(a+b)/w
            assert variation(delta)[l]<=eta*(abs(a)+abs(b))/abs(w)
    print('PASS two separate coefficients visible at last input 0')
def controls(sample):
    def bad(k,d):
        try:verify(d,P[0],P[0])
        except AssertionError:print('PASS rejected',k)
        else:raise AssertionError(k)
    d=copy.deepcopy(sample)
    inc(d,177,0,out(1,0),Q(1,10**6))
    inc(d,177,0,out(2,0),-Q(1,10**6))
    bad('uncancelled read perturbation preserving row mass',d)
    d=copy.deepcopy(sample)
    d['layers'][1][0]['read'][0]={}
    bad('defective seventh answer',d)
    d=copy.deepcopy(sample)
    d['layers'][1][0]['next_read'][0]={}
    bad('defective transition',d)
    bad('wrong p profile',machine(P[1],P[0]))
    bad('wrong q profile',machine(P[0],P[1]))
def marked():
    signed=json.loads((here/'sixteen.json').read_text(),object_pairs_hook=unique)
    v=runpy.run_path(str(here.parent/'verify_example.py'))
    v['check'](signed)
    assert signed['family']=='cyclic-1'
    points={tuple(map(Q,s)) for s in signed['barycentric']}
    answer=set()
    for t in product((-1,0,1),repeat=3):
        q=tuple(Q(z+3,16) for z in t)
        q=q+(1-sum(q),)
        f=functions(q)
        assert point(q)
        if not any(f):answer.add(q)
        assert any(f)==any(any(hidden(p,q)) for p in P)
    assert len(answer)==16 and points==answer
    print('PASS all ternary nodes and the independent signed-grid export')
    return min(answer)
def certify():
    q=marked()
    slopes()
    stencils()
    old=None
    h=sha256()
    for i,j in product(range(4),repeat=2):
        for a,b in product((-1,1),repeat=2):
            d=model(P[i],P[j],Q(a),Q(b))
            z=verify(d,P[i],P[j])
            if old is None:old=z
            else:
                for x,y in zip(old,z,strict=True):
                    for key in x:x[key]&=y[key]
            h.update(save(d))
        print('PASS independent box corners',i,j,flush=True)
    assert len(old)==188 and all(len(r)==70 and all(r.values()) for r in old)
    freq=Counter(m.bit_count() for row in old for m in row.values())
    assert freq=={1:62,2:23,3:15,4:27,5:13033}
    print('PASS minimizers by multiplicity',sorted(freq.items()))
    print('PASS common minimizers',len(old)*70,'over 64 vertices',h.hexdigest())
    print('PASS all three stops optimum reads, earlier losses zero, mean 48/15625 peak 17/252')
    for p,t in [(P[0],q),(P[1],centre),(P[3],P[3]),(centre,centre)]:
        d=machine(p,t)
        verify(d,p,t)
        print('PASS actual profile',sha256(save(d)).hexdigest())
    controls(machine(P[0],P[0]))
    print('PASS signed sampler')
def parse(z):
    p=tuple(map(Q,z.split(',')))
    if not point(p):raise ValueError('use four nonnegative rationals summing to one')
    return p
if __name__=='__main__':
    if len(sys.argv)==1:certify()
    elif len(sys.argv)==4 and sys.argv[1]=='--emit':
        p,q=map(parse,sys.argv[2:])
        d=machine(p,q)
        verify(d,p,q)
        sys.stdout.buffer.write(save(d))
    else:raise SystemExit('signed.py [--emit p q]')
