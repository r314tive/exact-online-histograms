"""Small direct check of both chords, all q-slopes/p-slopes and common transitions."""
from collections import Counter
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,resource,os,json,gzip,platform,itertools,time
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd=Path(__file__).resolve().parent
print(sys.version,platform.platform(),platform.machine(),os.nice(0))
file=wd/'maximum.json.gz'
data=file.read_bytes()
print('self',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
print('table',hashlib.sha256(data).hexdigest())
doc,axes=json.loads(gzip.decompress(data))
a,b,c=doc['layers']
assert len(c)==188
Y=[''.join(t)for t in itertools.combinations_with_replacement('01234',5)]
C=range(5)
I=list(range(1,5))
def base(l,t):
 r=c[l]
 return Counter({Y[int(k)]:Q(v) for k,v in (r['skip'] if t<0 else r['read'][t]).items()})
def delta(l,t):
 h=[Counter()for _ in range(8)]
 for z,m,s,y,*x in axes:
    if l==m and s in (-1,t):
        for d,w in zip(h,x,strict=True):d[Y[y]]+=Q(w)
 return h
def obs(l,t,i,j):
 h=delta(l,t)
 out=base(l,-1)+base(l,t)
 out.update(h[i-1]);out.update(h[j+3])
 assert min(out.values())>=0 and sum(out.values())==1
 return +out
def tv(v,w):
 return sum(abs(v[k]-w[k])for k in (v.keys()|w.keys()))/2
best=[(Q(),None),(Q(),None)]
for l in range(188):
 for t in C:
    h=delta(l,t)
    for k in (0,1):
        for i,j in itertools.combinations(I,2):
            x=tv(h[4*k+i-1],h[4*k+j-1])
            if x>best[k][0]:best[k]=x,(l,t,i,j)
assert [v for v,_ in best]==[Q(1,7),Q(139,145)]
print('best',best)
def weighted(v,n=290):return {k:str(x*n)for k,x in sorted(v.items())}
for i in I:
 v=obs(172,0,i,2);w=obs(172,0,i,3)
 assert tv(v,w)==Q(139,145)
 assert (v&w)==Counter({'00134':Q(12,290)})
 print('p',i,'q=2',weighted(v),'q=3',weighted(w))
for j in I:
 l,t,i,k=best[0][1]
 assert tv(obs(l,t,i,j),obs(l,t,k,j))==Q(1,7)
print('incoming 172 x738',[(s,t,str(738*Q(row['172'])))for s,r in enumerate(b)for t,row in enumerate([r['next_skip'],*r['next_read']],-1)if '172'in row])
for s in (133,134,170,135,136,174,137,138,176,139,140,177):
 print('skip mass',s,56*sum(map(Q,b[s]['skip'].values())))
print('success',time.process_time())
