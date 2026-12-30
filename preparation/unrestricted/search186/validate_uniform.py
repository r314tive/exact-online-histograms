"""Full affine basis, seven price levels, exact changes including q and transfer."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
import runpy,sys,platform,os,json
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
short=runpy.run_path(str(home/'uniform.py'))
orig=runpy.run_path(str(home.parent/'variation'/'affine.py'))
env=short['env']
I=env['I']
def basis():
 model=runpy.run_path(str(home.parent/'first-attack'/'upper.py'))
 orig['span_check'](env,model,short)
def corners():
 ref,axes,sec=map(short.get,('central','axes','sec'))
 make,encode=map(short.get,('make','encode'))
 bar,unit=map(env.get,('bar','unit'))
 stars=short['tools']['stars']
 for p,q in [*product(map(unit,I),repeat=2),(bar,bar)]:
    direct=json.loads(encode(*make(stars(p),q,{})))
    assert direct==sec['lift'](ref,axes,p,q)
 print('PASS 16 corners and center, star specialization identical to stored uniform190')
 lips=[]
 for i in I:
    for r in [1,2]:
       j=short['k'](i)+r
       vals={u:short['output'](short['qrows'][u,j])for u in I}
       lips.append(max(short['tv'](vals[u],vals[v])for u,v in combinations(I,2)))
 print('q Lipschitz coefficients',*lips)
 assert max(lips)<=Q(16,65)
def sample():
 bar,unit=map(env.get,('bar','unit'))
 def point(*vec):return tuple(Q(a,sum(vec)) for a in vec)
 edgept=lambda n:point(n,16-n,0,0)
 v=unit(2)
 cases=[(0,[bar,bar]),(6,[v,edgept(6)]),(8,[v,edgept(7)]),
        (8,[v,edgept(12)]),(11,[v,edgept(14)]),(12,[v,edgept(15)]),
        (10,[point(9,9,1,1),point(1,1,9,9)]),
        (9,[point(0,4,1,0),point(0,3,0,2),point(2,1,1,1)])]
 for expected,P in cases:
    profiles=list(zip(P,[bar]+[point(2,5,7,9)]*(len(P)-1)))
    doc=env['certificate'](profiles)
    assert doc['p']['price']==expected
    print('checking p price',expected,doc['p']['group'],doc['p']['fixed'],flush=True)
    short['audit'](profiles,doc,range(len(profiles)))
if __name__=='__main__':
 if not sys.argv[1:] or 'corners' in sys.argv:corners()
 if not sys.argv[1:] or 'basis' in sys.argv:basis()
 if not sys.argv[1:] or 'sample' in sys.argv:sample()
