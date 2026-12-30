from pathlib import Path
import runpy, os, sys, platform, json, gzip, copy
from fractions import Fraction as Q
from collections import defaultdict, Counter
from itertools import permutations, product, combinations_with_replacement
assert __debug__ and os.nice(0)>=15
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
basepath=Path(__file__).resolve().parent
u=basepath.parent
face=runpy.run_path(str(u/'common/rows.py'))
z=runpy.run_path(str(u/'ref-move/zero.py'))
A,I,Y,Uold,unit,getrow,readcoeff,residual,reach,word,index,mass=map(z.get,('A','I','Y','Uold','unit','getrow','readcoeff','residual','reach','word','index','mass'))
spdir=u/'ref-displaced/spectrum'
src=(spdir/'tflex.py').read_text()
src=src[src.index("sp=face['sp']"):src.index('for i,r in enumerate(aff):')]
s=(spdir/'flex.py').read_text()
src=src[:src.index("print('rank'")]+"""
count=Counter(k for r in eqs for k in r)
badcount=0
for r in sorted(eqs,key=len):
 v=B.reduce(r)
 if v:
  if len(v)==1 and -1 in v:
   badcount+=1
   if badcount<=10:print('BAD',[(names[k] if k!=-1 else 'const',str(x))for k,x in r.items()][:15])
   continue
  xi=min((k for k in v if k!=-1),key=lambda j:(count[j],abs(v[j]),j))
  B.pos[xi]=len(B.by)
  B.by[xi]=v
print('bad count',badcount)
"""
C=compile(src,'linear fit','exec')
def initial(b,c): pass
def basic(p,q):
 obj=copy.deepcopy(doc)
 a,b,c=obj['layers']
 for _,l,k,y,*x in axes:
  row=c[l]['skip']if k==-1 else c[l]['read'][k]
  v=Q(row.get(str(y),0))+sum(Q(t)*u for t,u in zip(x,(*p,*q),strict=True))
  assert v>=0
  if v:row[str(y)]=str(v)
  else:row.pop(str(y),None)
 return obj
def perm(v):return [v[i-1]for i in pi[1:]]
def flip(v):return word(*(pi[t] for t in v))
def fliplabel(l):
 if l<158:return 153+pi[l-153]
 if l<162:return 157+pi[l-157]
 if l<166:return 161+pi[l-161]
 i,k=divmod(l-166,5)
 return 166+5*(pi[i+1]-1)+k
def swap(p,q,fill=False):
 obj=basic(p,q)
 a,b,c=obj['layers']; old=basic(perm(p),perm(q))['layers'][2]
 for l in range(153,186):
  j=fliplabel(l)
  after=Counter({(pi[k],flip(v)):Q(mass(j),mass(l))*x for (k,v),x in residual(old[j]).items()})
  before=residual(c[l])
  if l>=162:assert sum(before.values())==sum(after.values()),(l,j,before,after)
  for (k,v),x in before.items():readcoeff(c[l],k,v,-x)
  for (k,v),x in after.items():readcoeff(c[l],k,v,x)
  if l<162:c[l]['skip']={str(index(flip(Y[int(w)]))):v for w,v in old[j]['skip'].items()}
 if N==189:return obj
 assert not c[158]['read'][0]
 c[158]=c.pop()
 c[84]['skip']={str(index((1,1,2,3,4))):'1'}
 c[84]['read']=[{} for _ in A]
 return obj
def solve(pair):
 global pi,doc,axes
 pi=(0,*pair)
 doc,axes=json.loads(gzip.decompress((u/'ref-move/zero189.json.gz').read_bytes()))
 env=dict(globals())
 exec(compile(src.replace('range(188)','range(N)'),'fit','exec'),env)
 if env.get('x'):return env['out']
if __name__=='__main__':
 N=189
 for pair in [(4,2,3,1)]:
  print('pair',pair)
  try:
   fit=solve(pair)
   if fit:
    fn=basepath/('fit-%s.json.gz'%(''.join(map(str,pair))))
    print('ok',pair)
  except (ValueError,AssertionError) as err:
   import traceback
   traceback.print_exc(limit=5)
