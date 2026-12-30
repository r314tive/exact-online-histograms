from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).resolve().parents[1]/'common/rows.py')).items() if not k.startswith('__')})
for i in I:
 a,b=Q(123,112),Q(138,112)
 vals=[lin((a,F((K[i],0),0,U[i]))),lin((b,F(R(i,min(notin(i))),0,U[i]))),lin((b,F((K[i]+1,0),0,U[i]))),lin((a,F((K[i],-1),0,U[i])))]
 print('i',i)
 for x,y,z,t in [(1,-2,0,0),(1,-1,1,0),(0,1,0,1),(1,0,1,1),(0,1,-1,0),(0,0,1,-1)]:
  rr=basis.reduce(lin(*zip([x,y,z,t],vals)))
  print((x,y,z,t),len(rr),list((lp.var[j]if j>=0 else 'C',val)for j,val in rr.items())[:12])
