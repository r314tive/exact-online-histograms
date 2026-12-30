from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations_with_replacement,combinations,product
from pathlib import Path
import gzip,json,hashlib,time,sys,os,platform
assert __debug__ and os.nice(0)>=15
path=Path(__file__).resolve()
print(sys.version,platform.platform(),platform.machine(),os.nice(0),'sha256',hashlib.sha256(path.read_bytes()).hexdigest())
start=time.process_time()
src=(path.parents[1]/'confined188/cap.json.gz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='f7187f98bac87550bc55536e425e37ba1a72d335781cdbcd186a05cc8afa6702'
b,co=json.loads(gzip.decompress(src))
A=range(5)
I=range(1,5)
cells=[''.join(t)for t in combinations_with_replacement('01234',5)]
first,sec,last=b['layers']
def add(x,i):return ''.join(sorted(x+str(i)))
orig=[{(c,cells[int(y)]):F(v)for c,g in enumerate([t['skip'],*t['read']],-1)for y,v in g.items()}for t in last]
def base(p,q):
 out=[Counter(t)for t in orig]
 for layer,i,c,k,*z in co:
    assert layer==1
    out[i][c,cells[k]]+=F(z[p-1])+F(z[q+3])
 return out
incoming=defaultdict(list)
for s,g in enumerate(sec):
 for c,gg in enumerate([g['next_skip'],*g['next_read']],-1):
    for l,x in gg.items(): incoming[int(l)].append((s,c,F(x)))
def show(i,w=1,p=1,q=1):
 t=base(p,q)[i]
 print(i,'in',len(incoming[i]),*(str((s,c))+' '+str(x) for s,c,x in incoming[i] if s in [33,44] or len(incoming[i])<=5))
 print('S',*[str(y)+':'+str(w*f) for (a,y),f in sorted(t.items()) if a==-1 and f])
 old={y.replace(str(c),'',1) for c,y in t if c>=0}
 for x in sorted(old):
    xs=[t[c,add(x,c)]*w for c in A]
    if not any(xs):continue
    print('P',x,' '.join(map(str,xs if min(xs)<max(xs) else xs[:1])))
if __name__=='__main__':
 for i in range(167,188):
    show(i,([212 if i==167 else 324,540,12,12,12][(i-167)%5]))
 for s in sorted({s for i in range(167,188) for s,c,x in incoming[i]}):
    print('state',s)
    print(sec[s])
 for i,t in enumerate(last[:167]):
    ys=[cells[int(y)]for y in t['skip']]
    xs=set(cells[int(y)].replace(str(c),'',1)for c,r in enumerate(t['read'])for y in r)
    if all(set(x)<=set('0134') and x.startswith('0')for x in ys+list(xs)):show(i)
