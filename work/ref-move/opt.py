"""Exact LP using confined188 coefficients. No writes by imported project code."""
from fractions import Fraction as F
from collections import Counter
import os,sys,runpy,json,gzip,time,hashlib,platform
from pathlib import Path
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
u=wd.parent
start=time.process_time()
def stamp():
 print(sys.version,platform.platform(),platform.machine(),'nice',os.nice(0))
 for f in (Path(__file__),u/'confined188/model.py',u/'limit189/model.py',u/'confined188/generate.py',u/'limit189/generate.py',u/'confined188/cap.json.gz'):
    print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
def elapsed():return round(time.process_time()-start,3)
def build(choices='flat'):
 e=runpy.run_path(str(u/'confined188/model.py'))['model'](F(14),choices)
 e['build']()
 return e
def solve(e):
 ns,plus,rows=list(e['names']),e['plus'],e['rows']
 sol=e['solve']()
 if not sol:return
 n=len(ns)
 roots={i for i,v in enumerate(sol)if v=={i:1}}
 d={};cost={}
 for i,v in enumerate(sol):
  if i in roots or not v:continue
  if v.get(-1,0)<0:
   d[i+n]={k:-x for k,x in v.items()}|{i:F(1)}
   plus(cost,d[i+n],-1)
  else:d[i]=v.copy()
 print('phase',len(d),'rows',len(cost),'price',float(cost.get(-1,0)),elapsed(),flush=True)
 def move(i,j):
    v=d.pop(i);q=v.pop(j)
    if i<n:v[i]=F(-1)
    v={k:-a/q for k,a in v.items()}
    for a in d.values():
      if j in a:plus(a,v,a.pop(j))
    d[j]=v
    if j in cost:plus(cost,v,cost.pop(j))
 def phase(first):
  prior=cost.get(-1,0);count=0
  for step in range(12000):
   enter=[k for k,x in cost.items()if k!=-1 and x>0]
   if not enter:
    assert not first or not prior,(prior,step)
    print('opt',step,'value',prior,elapsed(),flush=True)
    return prior
   j=min(enter) if count>100 else max(enter,key=lambda k:(cost[k],-k))
   opts=[(k,v)for k,v in d.items()if j in v and v[j]<0]
   if count>100:i=min(opts,key=lambda kv:(-kv[1].get(-1,0)/kv[1][j],kv[0]))[0]
   else:i=min(opts,key=lambda kv:(-kv[1].get(-1,0)/kv[1][j],kv[0]<n,len(kv[1]),kv[0]))[0]
   move(i,j)
   assert cost.get(-1,0)>=prior
   count=0 if prior<cost.get(-1,0)else count+1
   prior=cost.get(-1,0)
  raise ValueError('timeout')
 phase(True)
 for i in list(d):
    if i<n:continue
    assert not d[i].get(-1,0)
    if d[i]:move(i,min(d[i]))
    else:del d[i]
 def optimize(obj,detail=False):
    cost.clear()
    for nm,x in obj.items():
      i=e['names'][nm]
      if i in d:plus(cost,d[i],x)
      elif sol[i]:plus(cost,{i:1},x)
    val=phase(False)
    y={i:d.get(i,{}).get(-1,F(0))for i in range(n)}
    assert min(y.values())>=0
    assert all(not sum(a*(y[k]if k!=-1 else 1)for k,a in r.items())for r in rows)
    out=Counter({nm:y[i]for nm,i in e['names'].items()if y[i]})
    assert val==sum(out[k]*x for k,x in obj.items())
    if detail:print('proof',[(ns[k],str(x))for k,x in cost.items()if k!=-1])
    return val,out
 return optimize
def summ(e,out):
 for i in '1234':
    print(i,[(k,str(12*v))for k,v in out.items()if k[0]in('N','extra','P') and k[1]==i])
def target(e,i='2'):
 V=e['V']
 return {(('N',j,V(i,j)) if j!='1' else ('own',V(i,j))):12 for j in e['rest'](i)}|{('N',i,V(i,j)):12 for j in e['rest'](i)}
def save(out,name):
 data=(json.dumps([[*k,str(v)]for k,v in out.items()],separators=(',',':'))+'\n').encode()
 dst=wd/(name+'-sol.json.gz')
 if not dst.exists():dst.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
 assert gzip.decompress(dst.read_bytes())==data
 print(name,len(data),hashlib.sha256(data).hexdigest())
if __name__=='__main__':
 stamp()
 e=build()
 opt=solve(e)
 for i in '234':
    obj=target(e,i)
    print('target',i,obj)
    val,out=opt(obj,True)
    summ(e,out)
    save(out,'trial-'+i)
