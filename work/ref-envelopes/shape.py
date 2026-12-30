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
src+=s[s.index('def feasible('):s.index('    Path(__file__)')]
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
  if 153<=l<158: after=z['rz'](l-153,shape)
  if 158<=l<162:
   theta=theta1 if j==158 else theta2 if j==159 else 0
   after={k:x*theta for k,x in z['rr'](l-157,shape).items()}
   c[l]['skip']={w:str((1-theta)/Q(3)) for w in c[l]['skip']}
  for (k,v),x in after.items():readcoeff(c[l],k,v,x)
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
 exec(C,env)
 if env.get('x'):return env['out']
if __name__=='__main__':
 theta1=Q(0);theta2=Q(2,11)
 for pair,shape in [((1,2,3,4),Q(1)), ((1,2,3,4),Q(1,2)), ((4,2,3,1),Q(1)),((4,2,3,1),Q(0))]:
  print('pair',pair,shape)
  try:
   fit=solve(pair)
   if fit:
    fn=basepath/('fit-%s.json.gz'%(''.join(map(str,pair))))
    fn.open('xb').write(gzip.compress(json.dumps(fit,sort_keys=True,separators=(',',':')).encode(),mtime=0))
    break
  except (ValueError,AssertionError) as err:
   import traceback
   traceback.print_exc(limit=5)
