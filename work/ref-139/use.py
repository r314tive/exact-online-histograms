from pathlib import Path
import runpy
wd=Path(__file__).resolve().parent
globals().update({k:v for k,v in runpy.run_path(str(wd/'inspect.py')).items() if not k.startswith('__')})
spc=runpy.run_path(str(w/'ref-displaced/spectrum/spectrum.py'))
opt=runpy.run_path(str(w/'ref-displaced/optimal/construct.py'))
def movevector(v):
 return [{(c,cells[int(y)]):F(x)for c,g in enumerate([t['skip'],*t['read']],-1)for y,x in g.items()}for t in v]
def get0(layer):
 return {(s,c,int(k)):F(x)*56 for s,r in enumerate(layer)for c,g in enumerate([r['next_skip'],*r['next_read']],-1)for k,x in g.items()}
def model(p,q):
 P,Q=[[int(i==j) for i in I]for j in (p,q)]
 return [movevector(d['layers'][2])for d in [opt['emit'](P,Q),spc['example'](1,P,Q)]]
def summary():
 a,d=model(1,1)
 aa=base(1,1)
 print('cap split pure difference',[i for i in range(166)if diff(aa[i],Counter(a[i]))])
 print('spec split pure difference',[i for i in range(166)if diff(Counter(a[i]),Counter(d[i]))])
 A,B,C=map(get0,[sec,opt['doc']['layers'][1],spc['doc']['layers'][1]])
 t=diff(Counter(C),Counter(B))
 print('num',len(t),'negative',[(x,str(A.get(x,0)+z))for x,z in t.items()if z+A.get(x,0)<0][:50])
 print('in 153-165 cap/split',[(x,str(z))for x,z in diff(Counter(A),Counter(B)).items()if 153<=x[2]<=165])
 print('dynamic delta',[(x,str(z))for x,z in t.items()if 162<=x[2]<=186])
 if True:
   for l in range(162,186):
      ra,rb,rc=[res(Counter(v[l]))for v in [aa,a,d]]
      print(l,'cap split old diff',[(k,str(z))for k,z in diff(ra,rb).items()][:8],'spec split delta',[(k,str(z))for k,z in diff(rc,rb).items()][:12])
if __name__=='__main__':summary()
