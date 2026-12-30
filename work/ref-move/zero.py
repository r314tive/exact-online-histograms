"""Look for a zero-input residual split on either seed.
Uses the approach of ref-displaced/spectrum/{blend,tflex,flex}.py.
All changes are to in-memory objects. Inputs are read-only."""
from pathlib import Path
import runpy, os, sys, json, gzip, hashlib, platform, copy
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
spdir=u/'ref-displaced/spectrum'
A=tuple(range(5))
I=A[1:]
Y=list(combinations_with_replacement(A,5))
def word(*v):return tuple(sorted(v))
Uold=[word(*(set(A)-{i})) for i in A]
def index(v):return Y.index(word(*v))
def getrow(r,c):return r['next_skip']if c<0 else r['next_read'][c]
def reach(r,c):
    out=Counter({int(k):Q(x)for k,x in r['next_skip'].items()})
    out.update({int(k):Q(x)for k,x in r['next_read'][c].items()})
    return out
def residual(r):
    outs=Counter()
    for c in A:
        for y,x in r['read'][c].items():
            v=list(Y[int(y)]);v.remove(c)
            outs[c,tuple(v)]=Q(x)
    for v in set(v for c,v in outs):
        z=min(outs[c,v] for c in A)
        for c in A:outs[c,v]-=z
    return +outs
def readcoeff(t,c,v,x):
    y=str(index((*v,c)))
    old=t['read'][c]
    value=Q(old.get(y,'0'))+x
    assert value>=0,(y,v,x,t)
    if value:old[y]=str(value)
    else:old.pop(y,None)
def rz(i,t):
    out=Counter()
    for c in A:
        if c!=i:out[c,Uold[i]]=Q(1)
        elif i==1:out[c,Uold[2]]=Q(1)
        elif i==2:out[c,Uold[1]]=Q(1)
        else:
            out[c,Uold[1]]=1-t
            out[c,Uold[2]]=t
    return +out
def rr(i,t):
    z=Counter({(c,Uold[j]):Q(1,3)for c in A for j in A if c!=j})
    z.subtract({k:x/3 for k,x in rz(i,t).items()})
    return +z
def reset(r,Z):
    r['read']=[{} for _ in A]
    for (t,v),x in Z.items():readcoeff(r,t,v,x)
def zfix(obj):
    a,b,c=obj['layers']
    reset(c[154],rz(1,0))
    reset(c[158],{k:x*Q(2,11) for k,x in rr(1,0).items()})
    z=rz(1,0)
    z[0,Uold[1]]=0
    z[0,Uold[0]]=1
    reset(c[162],{k:x*Q(4,31) for k,x in z.items()if x})
    return obj
def initial(b,c):
    for i in A:reset(c[153+i],rz(i,xx))
    for i in [1,2]:
        theta=theta1 if i==1 else theta2
        for v in c[157+i]['skip']:c[157+i]['skip'][v]=str((1-theta)/3)
        reset(c[157+i],{k:x*theta for k,x in rr(i,xx).items()})
def init(n,t=Q(1,2),th1=Q(2,11),th2=Q(2,11)):
    global N,xx,theta1,theta2,doc,axes
    N=n;xx=t;theta1=th1;theta2=th2
    doc,axes=json.loads(gzip.decompress((wd/('seed20.json.gz'if N==188 else 'seed38.json.gz')).read_bytes()))
    print('INIT',N,t,th1,th2)
pi=(0,2,1,3,4)
def flip(v):return word(*(pi[x]for x in v))
def perm(v):return [v[i-1]for i in pi[1:]]
def mass(l):
    if l<166:return Q(1)
    i,k=divmod(l-166,5)
    return [24,Q(53,3)if i==0 else Q(27),45,45,Q(35,3)if not i else Q(21,2)][k]
def fliplabel(l):
    if l<166:return 161+pi[l-161]
    i,k=divmod(l-166,5)
    return 166+5*(pi[i+1]-1)+k
def basic(p,q):
    obj=copy.deepcopy(doc)
    for t,l,c,y,*x in axes:
        val=sum(Q(a)*b for a,b in zip(x,(*p,*q),strict=True))
        row=obj['layers'][2][l]
        rx=row['skip'] if c<0 else row['read'][c]
        val+=Q(rx.get(str(y),0))
        assert val>=0
        if val:rx[str(y)]=str(val)
        else:rx.pop(str(y),None)
    return obj
def swap(p,q):
    obj=zfix(basic(p,q))
    a,b,c=obj['layers']
    old=zfix(basic(perm(p),perm(q)))['layers'][2]
    for l in range(162,186):
        z=fliplabel(l)
        before=residual(c[l])
        after=Counter({(pi[k],flip(v)):Q(mass(z),mass(l))*x for (k,v),x in residual(old[z]).items()})
        assert sum(before.values())==sum(after.values()),(l,before,after)
        for (k,v),x in before.items():readcoeff(c[l],k,v,-x*xx)
        for (k,v),x in after.items():readcoeff(c[l],k,v,x*xx)
    return obj
def solve():
    face=runpy.run_path(str(u/'common/rows.py'))
    src=(spdir/'tflex.py').read_text()
    src=src[src.index("sp=face['sp']"):src.index('for i,r in enumerate(aff):')]
    src=src.replace('range(188)','range(N)')
    s=(spdir/'flex.py').read_text()
    src+=s[s.index('def feasible('):s.index('    Path(__file__)')]
    env=dict(globals(),face=face)
    exec(compile(src,'zero-fit','exec'),env)
    if env.get('x'):return env['out']
def store(out):
    data=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
    file=wd/('fit-%u-%s.json.gz'%(N,str(xx).replace('/','_')))
    if not file.exists():file.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    assert gzip.decompress(file.read_bytes())==data
    print('saved',file.name,'size',len(gzip.compress(data)),'raw sha256',hashlib.sha256(data).hexdigest())
def unit(i):return tuple(Q(k==i)for k in I)
def laws(row):
    return [Counter({k:Q(x)for k,x in row['skip'].items()})+Counter({k:Q(x)for k,x in r.items()}) for r in row['read']]
def distance(t,v):
    return max(sum(abs(a[k]-b[k])for k in a.keys()|b.keys())/2 for a,b in zip(t,v))
def test():
    arr={i:[laws(r)for r in swap(unit(i),unit(1))['layers'][2]]for i in I}
    print('p',[(l,str(max(distance(arr[i][l],arr[j][l])for i,j in permutations(I,2))))for l in range(166,187)])
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    init(int(sys.argv[1]),*map(Q,sys.argv[2:]))
    test()
    out=solve()
    if out:store(out)
