"""Common transitions at the optimal response price using 190+g states.

Input and certificate formats from ../variation/envelope.py. No permutation,
pivot, exceptional correction or extra label when all four rows split.
Reuses only the two JSON files and earlier standard-library verifiers.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from contextlib import redirect_stdout
from itertools import combinations
import argparse,runpy,sys,json
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
proj=home.parent
env=runpy.run_path(str(proj/'variation'/'envelope.py'))
tools=runpy.run_path(str(proj/'variation'/'regular.py'))
sec=runpy.run_path(str(proj.parent/'constrained'/'section.py'))
I,A=env['I'],tuple(range(5))
Y=sec['Y']
U={i:tuple(j for j in A if i!=j)for i in A}
K=dict(zip(I,(44,33,26,20)))
alpha,beta=Q(123,112),Q(69,56)
def V(i,j):return (0,0,*env['rest'](i,j))
def k(i):return 170+5*(i-1)
def combine(*terms):
    out=Counter()
    for s,row in terms:
        for j,t in row.items():out[j]+=s*t
    return Counter({j:x for j,x in out.items()if x})
def mass(row):
    assert row and min(row.values())>=0
    m={sum(v for (c,h),v in row.items()if c<0 or c==d)for d in A}
    assert len(m)==1
    return m.pop()
def normalized(row):return combine((1/mass(row),row))
def decode(row):
    res=Counter()
    for c,rr in enumerate([row['skip'],*row['read']],-1):
        for j,t in rr.items():
            v=list(Y[int(j)])
            if c>=0:v.remove(c)
            res[c,tuple(v)]+=Q(t)
    for v in set(y for c,y in res if c>=0):
        m=min(res[c,v] for c in A)
        if m:
            res[-2,v]=m
            for c in A:res[c,v]-=m
    return +res
def output(row,flag=False):
    r=Counter()
    for (c,v),w in row.items():
        for d in ((-1,) if flag and c==-1 else A if c<0 else (c,)):
            if c==-1:r[(-1 if flag else d),v]+=w
            else:r[d,tuple(sorted((*v,d)))]+=w
    return r
def encode(laws,tr):
    def send(row):
        return {str(k):str(t/56)for k,t in sorted(row.items())if t}
    last=[]
    for j in range(len(laws)):
        r=output(laws[j],True)
        def part(d):return {str(Y.index(v)):str(t)for (c,v),t in r.items()if c==d and t}
        last.append(dict(skip=part(-1),read=[part(d)for d in A]))
    mid=[]
    for i,base in enumerate(central['layers'][1]):
        mid.append(base|{'next_skip':send(tr.get((i,-1),{})),'next_read':[send(tr.get((i,d),{}))for d in A]})
    return sec['normalize'](dict(k=5,layers=[central['layers'][0],mid,last]))
def read(path):return json.loads(path.read_bytes(),object_pairs_hook=env['unique'])
central=read(home/'uniform190.json')
assert central['layers'][0]==read(proj.parent/'exact'/'data'/'machine179.json')['layers'][0]
axes={tuple(r[:4]):tuple(map(Q,r[4:]))for r in read(home/'uniform190-axes.json')}
assert all(t==1 for t,i,c,j in axes)
L={i:decode(o)for i,o in enumerate(central['layers'][2])}
T={(s,b):Counter({int(k):56*Q(v)for k,v in rr.items()})for s,z in enumerate(central['layers'][1])
   for b,rr in enumerate([z['next_skip'],*z['next_read']],-1)if rr}
assert len(L)==190 and len(T)==1046
assert json.loads(encode(L,T))==central
bar=env['bar']
unit=env['unit']
qrows={}
for h in I:
    doc=sec['lift'](central,axes,bar,unit(h))
    for j in I:
        for r in (1,2):qrows[h,k(j)+r]=decode(doc['layers'][2][k(j)+r])
def core(i,y):
    # y keys are (source, root, destination); both P and F_0 use the mean.
    D,B=Counter(),Counter()
    for j in env['rest'](i):
        for src,dst,row in ((i,j,B),(j,i,D)):
            v=V(i,j)
            avg=sum(y[src,c,dst]for c in I)/4
            row[-2,v]=Q(3,2)-2*avg
            row[0,v]=2*avg
            for c in I:row[c,v]=2*y[src,c,dst]
    for c in A:
        B[c,U[i]]=Q(1,2) if c==0 else Q(2*int(c==i))
        D[c,U[i]]=2-B[c,U[i]]
    assert mass(B)==5 and mass(D)==6
    return +D,+B
deltas={}
yc=tools['stars'](bar)
for i in I:
    di,ai=core(i,yc)
    d0=combine((24,L[k(i)]),(-1,di))
    a0=combine((45,L[k(i)+3]),(-1,ai))
    assert mass(d0)==18
    assert {t:v for t,v in a0.items()if v<0}=={(c,U[i]):-Q(1,2)for c in (0,i)}
    assert ai==combine((5,L[k(i)+4]))
    deltas[i]=d0,a0
    for j,w in enumerate([{(K[i],-1):24/alpha},{(K[i],0):Q(65,2)/alpha},
            {(K[i]+1,0):45/beta},{(K[i]+1,i):45/beta},
            {(K[i],0):5/alpha,**{(K[i]+1,c):5/beta for c in env['rest'](i)}}]):
        assert {ab:r[k(i)+j]for ab,r in T.items()if k(i)+j in r}==w
def constants(doc):
    group=env['parse_name'](doc['p']['group'])
    frozen=env['parse_name'](doc['p']['fixed'])
    H={}
    it=iter(map(Q,doc['p']['solution']))
    for i in group:
        row=Counter({(c,U[i]):Q(1,2) for c in [0,i]})
        for c in env['rest'](i):
            w={j:next(it)for j in env['rest'](i,c)}
            w[c]=(4 if i in frozen else 1)-sum(w.values())
            assert min(w.values())>=0
            for j,t in w.items():
                if t:row[c,V(i,j)]=t/2
        if i not in frozen:
            assert mass(row)==Q(1,2)
            H[i]=row
    return H,True,A
def valid(laws,tr):
    assert set(laws)==set(range(len(laws)))==set().union(*tr.values()) and tr.keys()==T.keys()
    for row in laws.values():
        assert mass(row)==1
        assert all(not all(row[c,v] for c in A) for v in set(y for c,y in row if c>=0))
    assert all(sum(T[ab].values())==sum(r.values()) and min(r.values())>0 for ab,r in tr.items())
def make(y,q,H,symmetric=True,perm=A):
    assert symmetric and perm==A
    laws=L.copy()
    tr={ab:r.copy()for ab,r in T.items()}
    for i in I:
        h=k(i)
        di,ai=core(i,y)
        d0,a0=deltas[i]
        laws[h]=normalized(combine((1,d0),(1,di)))
        for j in (h+1,h+2):laws[j]=combine(*[(q[t-1],qrows[t,j])for t in I])
        if i not in H:
            laws[h+3]=normalized(combine((1,a0),(1,ai)))
            laws[h+4]=normalized(ai)
            continue
        chunk=H[i]
        tag=len(laws)
        laws[tag]=normalized(chunk)
        laws[h+3]=normalized(combine((1,a0),(1,chunk)))
        laws[h+4]=normalized(combine((1,ai),(-1,chunk)))
        for row in tr.values():
            if h+4 in row:
                row[tag]=row[h+4]/10
                row[h+4]*=Q(9,10)
        tr[K[i]+1,i][h+4]=Q(9,2)/beta
        tr[K[i]+1,i][h+3]-=Q(9,2)/beta
    valid(laws,tr)
    assert len(laws)==190+len(H)
    return laws,tr
def dist(a,b):return sum(abs(x-y)for x,y in zip(a,b,strict=True))/2
def tv(left,right):
    if left==right:return Q()
    keys=left.keys()|right.keys()
    return max(sum(abs(left[k]-right[k])for k in keys if k[0]==c)/2 for c in A)
def audit(points,document,indices):
    price,_=env['check'](points,document)
    P=[p for p,q in points]
    frozen=env['parse_name'](document['p']['fixed'])
    z,family,doc=tools['choose'](P,document,env)
    active,good=env['check_family'](P,family)
    assert all(y[t]>=v for x,y in family for t,v in z.items())
    assert active==set(I)-set(frozen)
    assert 3*len(active)-len(active&good)==document['p']['price']
    H,_,_=constants(doc)
    t0=None
    signatures=[]
    variable=set()
    samples={}
    bound=Q(16,27) if len(frozen)==1 else Q(2,3)
    for pos,((p,q),(x,y))in enumerate(zip(points,family,strict=True)):
        laws,tr=make(y,q,H)
        if len(frozen)==1:
            laws=tools['rebalance'](laws,p,y,frozen,H,A,{'k':k,'V':V})
            valid(laws,tr)
        if t0 is None:t0=tr
        assert t0==tr
        sig={j:output(a)for j,a in laws.items()}
        if signatures:variable.update(j for j in laws if sig[j]!=signatures[0][j])
        signatures.append(sig)
        if pos in indices:
            v=encode(laws,tr)
            sec['verify'](v,p,q,len(laws))
            samples[pos]=v
    assert len(variable)==price and set(indices)==set(samples)
    ratio=Q()
    for i,j in combinations(range(len(points)),2):
        denom=max(dist(a,b) for a,b in zip(points[i],points[j],strict=True))
        num=max((tv(signatures[i][k],signatures[j][k])for k in variable),default=Q())
        assert num<=bound*denom,(price,i,j,num,denom,bound)
        if denom:ratio=max(ratio,num/denom)
    print('PASS stable',price,'width',len(laws),'pairs',len(points)*(len(points)-1)//2,
          'max ratio',ratio,'bound',bound,'decoded',len(samples),flush=True)
    return samples,ratio
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('points',type=Path,help='JSON array of [p,q] pairs with rational strings')
    parser.add_argument('--check',type=Path,help='load a price certificate instead of solving')
    parser.add_argument('--emit',type=int,help='output the machine at this zero-based position')
    a=parser.parse_args()
    with redirect_stdout(sys.stderr if a.emit is not None else sys.stdout):
        points=env['profiles'](json.loads(a.points.read_bytes()))
        if a.emit is not None and not 0<=a.emit<len(points):parser.error('position outside the parameter set')
        doc=env['certificate'](points) if not a.check else json.loads(a.check.read_bytes(),object_pairs_hook=env['unique'])
        samples,_=audit(points,doc,range(len(points)) if a.emit is None else [a.emit])
    if a.emit is not None:sys.stdout.buffer.write(samples[a.emit])
if __name__=='__main__':main()
