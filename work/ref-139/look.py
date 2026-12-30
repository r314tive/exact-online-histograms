from pathlib import Path
w=Path(__file__).resolve().parents[1]
file=w/'ref-upper-degree/replay.py'
exec(compile(file.read_text().split('def machine(')[0],str(file),'exec'),{'__file__':str(file),**globals()} if False else globals())
K=[None,44,33,26,20]
T=[None,153,113,110,108]
def pr(d):
 return ', '.join(k+'='+str(x) for k,x in sorted(d.items()) if x)
def report(p,q):
 v=base(p,q)
 for i in I:
  print('row',i)
  for s,a,t,n in [(K[i],123,0,'N'),(K[i]+1,138,0,'P'),(K[i]+1,138,-1,'h'),(K[i]+2,45,0,'C'),(T[i],15,0,'t')]:
   for k,x in (sec[s]['next_skip'] if t<0 else sec[s]['next_read'][t]).items():
    wt=F(x)*F(a,2)
    d=v[int(k)]
    pp=prep(d)
    f={y[1:]:wt*(z-pp[y[1:]])for (c,y),z in d.items()if c==0}
    print(n,k,wt,'skip',pr({y:wt*x for (c,y),x in d.items()if c<0}),'prep',pr({y:wt*x for y,x in pp.items()}),'F0',pr(f))
report(1,1)
