from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('cycle.py'))).items()if not k.startswith('__')})
for n,r0 in product((189,188),(0,12)):
 _,_,_,F,w=params(n,r0)
 def event(i,j,t,g,z,c):
    a=amended(n,P[i],P[j],r0,t,g,z)
    return Counter({k:v*w for k,v in obs(law(a['layers'][2][172]),c).items()})
 a=event(0,3,0,0,0,0)
 b=event(0,2,0,0,0,0)
 h=Counter({'00004':Q(1),'00003':-Q(1)})
 t=diff(event(0,3,1,0,0,0),a)
 g=diff(event(0,0,0,r0,0,0),event(0,0,0,0,0,0))
 assert tv(a,b)==12 and tv(t,Counter())==F and tv(g,Counter())==r0
 assert all(min(x[k] for x in (t,g,h))>=0 or max(x[k]for x in (t,g,h))<=0 for k in set().union(t,g,h))
 for i,j in product(range(4),repeat=2):
    H=[6,6,12,0][j]
    f=diff(event(i,j,0,0,0,0),a)
    assert f==Counter({k:v*H for k,v in h.items()})
 print('PASS c0 weighted E2 decomposition n,r,F,w',n,r0,F,w,'t',dict(t),'g',dict(g),'H',dict(h))
from math import pi,tan,asin,sqrt
def K(d):return d/tan(pi/(4*d))
def A(b,d):return d*sqrt(b*(1-b))/tan(asin(sqrt(b))/d)
for d in [2,3,4,5,6,8,10,20,50,100]:
 Kd=K(d)
 ff=lambda b:b+A(b,d)+A(1-b,d-1)
 b=max((j/10000 for j in range(1,5001)),key=ff)
 s=max(d*d,ff(b))
 def values(n):
    return [((params(n,r0)[3]*Kd+r0*K(d-1)+12*s)/params(n,r0)[4]/Kd,r0)for r0 in (0,12)]
 print('D, Kd, b, sigma(b), D², best ratio (B/KD,r) 189,188, 139/145',d,Kd,b,ff(b),d*d,*[max(values(n))for n in (189,188)],139/145)
