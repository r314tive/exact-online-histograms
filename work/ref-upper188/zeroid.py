from pathlib import Path
import runpy
b=runpy.run_path(str(Path(__file__).with_name('face.py')))
globals().update({k:v for k,v in b.items() if not k.startswith('__')})
def expr(*args):
 z=basis.reduce(lin(*args)|{-2:Q(1)})
 a=z.pop(-2)
 return {k:Q(x,a) for k,x in z.items()}
def show(*args):
 return ' '.join((str(v)+'*'+str(lp.var[k]if k!=-1 else 1))for k,v in expr(*args).items())
def ext(s,c):return lin(*[(1,F(s,c,v))for v in U.values()])
def Fc(s,c,j):return F(s,c,U[j])
i=3
u=132+2*i,0
v=(170,174,176,177)[i-1],0
z=137,0
for r in [u,v,z,E(i),D(i),B(i)]:
 print('BR',r,support(r))
 for x in [S(r,A),ext(r,0),*[Fc(r,0,c)for c in I],Fc(r,i,0)]:print(show((1,x)))
for c,j in [(0,3),(0,1),(0,2),(0,4),(3,0),(3,1),(3,2),(3,4),(1,3)]:
 print('DUAL',c,j,show((1,Fc(u,c,j)),(Q(41,168),Fc(v,c,j))))
