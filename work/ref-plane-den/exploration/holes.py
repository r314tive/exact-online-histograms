exec(open('cover.py').read().rsplit("if __name__",1)[0])
def holes(D,s,paths=None,limit=5000,method=0,detail=False):
 if paths is None:paths=[u[1:] for u in cells(D) if u[0]==s]
 tasks=[[(1,0,0),(0,1,0),(0,0,1)]];idx=0;sel=set();bad=[]
 while tasks:
  idx+=1
  P=tasks.pop();c=center(P)
  if idx>limit:raise RuntimeError
  key=missing=None
  for e,v,rows in paths:
   R=covers(rows,c)
   if not R:continue
   j=cost(P,R,c)
   if key is None or j>key:key=j;best=R;path=e,v
   if j[0]>0:break
  if key is None:
   hit=False
   for e,v,rows in paths:
    for r in rows:
     V=[dot(z,r) for z in P]
     if min(V)<0<max(V):
      tasks.append(clip(P,r,1));tasks.append(clip(P,r,-1));hit=True;break
    if hit:break
   if not hit:bad.append(P)
   continue
  sel.add(path)
  if detail:print(P,c,path)
  for r in best:
   S=clip(P,r,-1)
   if S:tasks.append(S)
   P=clip(P,r,1)
 if detail:print(sorted(sel))
 return idx,len(sel),len(bad),bad
if __name__=="__main__":
 for D in (7,8,9,10,11,12,13,14,15):
  for s in ((1,1),(-1,1)):
   t=monotonic();z=holes(D,s);print(D,s,*z[:-1],z[-1][:6],monotonic()-t,flush=True)
