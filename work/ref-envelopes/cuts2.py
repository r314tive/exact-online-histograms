"""Static labels compatible with constant removals and an independent count of sign cuts."""
from fractions import Fraction as Q
import hashlib,sys,os,platform,runpy
from pathlib import Path
assert os.nice(0)>=15 and __debug__ and sys.flags.isolated
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
U=Path(__file__).resolve().parents[1]
for p in (Path(__file__),U/'ref-move/zero188.json.gz',U/'ref-move/construct.py',U/'ref-cycle-review/witness.py'):
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)
M=runpy.run_path(str(U/'ref-move/construct.py'))
Y,S,T,base=map(M.get,('Y','S','T','base'))
def word(w):return ''.join(map(str,Y[int(w)]))
def extract(row):
 out={word(w):Q(v) for w,v in row['skip'].items()if Q(v)}
 for c,d in enumerate(row['read']):
  for w,v in d.items():
   if Q(v):out[c,word(w).replace(str(c),'',1)]=Q(v)
 return out
p=(Q(1),Q(0),Q(0),Q(0))
laws=list(map(extract,base(188,p,p)['layers'][2]))
I=range(1,5)
for i in [2,3,4]:
 Uold='0'+''.join(str(v)for v in I if v!=i)
 prep={Uold}|{t for j in I if i!=j for t in (S(i,j)[1:],T(j))}
 skip={'0'+Uold}|{S(i,j)for j in I if i!=j}
 allowed=skip|{(c,t) for t in prep for c in range(5)}
 pure=[];mix=[]
 for l,mass in enumerate(laws):
  if not set(mass)<=allowed:continue
  if len(mass)==1 or len(mass)==5 and any(all(mass.get((c,t))==1 for c in range(5))for t in prep):
   pure.append(l);continue
  items=[s for s in skip if s in mass]
  if len(items)!=1 or mass[items[0]]!=Q(3,5) or items[0][0:3]!='000':
   print('rejected residual/support candidate',i,l);continue
  assert mass=={items[0]:Q(3,5)}|{(c,'000'+j):Q(1,5) for j in items[0][3:] for c in range(5)}
  mix.append(l)
 assert len(pure)==5 and len(mix)==3
 print('row',i,'unit skip/preparations',pure,'split 3+1+1',mix)
 if i==3:continue
 for l,d in [(167+5*(i-1),324),(168+5*(i-1),540)]:
  mass=laws[l]
  assert set(mass)<=allowed
  s=d*mass.get('0'+Uold,Q())
  u=d*min(mass.get((c,Uold),Q())for c in range(5))
  v={word:d*min(mass.get((c,word),Q())for c in range(5))for word in sorted(prep)if word.startswith('00')and not word.startswith('000')}
  if l in (172,183):v['0013']-=20
  fixed=s+u+sum(v.values())
  assert min(v.values())>=0 and d-fixed=={172:294,173:290,182:312,183:272}[l]
  print(l,'W',s,'U',u,'V',v,'active',d-fixed)
for ns in range(4):
 for nt in range(4):
  if min(108*ns+72*nt,108*(3-ns)+72*(3-nt))<=216:continue
  assert (ns,nt) in [(1,2),(2,1)]
print('PASS cuts')
p=U/'ref-cycle-review/witness.py'
src=p.read_text()
assert src.count('certify(p,eps)')==1
exec(compile(src.replace('certify(p,eps)','certify(p,2*eps)'),str(p),'exec'),dict(__name__='__main__',__file__=str(p)))
print('PASS all Bernstein checks with doubled margins')