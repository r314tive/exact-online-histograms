import runpy
from pathlib import Path
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('audit.py'))).items()if not k.startswith('__')})
def expr(name,*args):
 r=basis.reduce(lin(*args,(1,{-2:Q(-1)})))
 den=-r.pop(-2)
 print(name, {str(lp.var[k])if k!=-1 else 'one':str(Q(v,den))for k,v in sorted(r.items())})
def check(name,*args):
 out=basis.reduce(lin(*args))
 print(name,len(out))
i=1
for name,f in [('P',Pr),('M',M),('N',N),('R',lambda i:R(i,2))]:
 expr(name+'U0',(scale(f(i)),F(f(i),0,U[i])))
check('sum F0U_P',*((beta,F(Pr(i),0,U[i]))for i in I),(-6,unit))
check('sum F0U_R',*((beta,F(R(i,min(notin(i))),0,U[i]))for i in I),(-2,unit))
check('F0U_R+P',(beta,F(R(i,2),0,U[i])),(beta,F(Pr(i),0,U[i])),(-2,unit))
check('F0U_N=2',(alpha,F(N(i),0,U[i])),(-2,unit))
check('sum W,V,F0U',*((alpha,F(N(i),0,U[i]))for i in I),(-4,unit))
check('column F0T',*((alpha,F(N(j),0,T(i)))for j in notin(i)),(2,q[i]),(-2,unit))
check('column PT',*((alpha,P(N(j),T(i)))for j in notin(i)),(-2,q[i]),(-7,unit))
for z in sorted(sp):
 if z in active:continue
 if U[i] in ss(z,0):
  print('possible U0',z,'nonresid',len(ss(z,-1)),len(ss(z,-2)))
  expr('it',(1,F(z,0,U[i])))
