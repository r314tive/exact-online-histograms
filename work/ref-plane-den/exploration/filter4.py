exec(open('generic.py').read().rsplit("if __name__",1)[0])
def sturm(A,lo,hi):
 if not A:return True
 if len(A)<2:return False
 if not at(A,lo) or not at(A,hi):return True
 seq=[A,deriv(A)]
 while len(seq[-1])>1:
  w=negrem(seq[-2],seq[-1])
  if not w:break
  seq.append(w)
 def V(t):
  signs=[v>0 for a in seq if (v:=at(a,t))]
  return sum(p!=q for p,q in zip(signs,signs[1:]))
 return V(lo)>V(hi)
def setup(S,R,A,C):
 K,pre,base=prep(S,R,A,C)
 H=common(pre,base)
 poles=[]
 for i in K:
  X,Y=mat(A,*zip(*(G[i][p] for p in S)))
  vv=small(cross(X,Y))
  if vv:poles.append((vv,i))
  else:
   v=max((X,Y),key=lambda p:sum(map(abs,p)))
   for z in [(1,0,0),(0,1,0),(0,0,1)]:
    vv=small(cross(v,z))
    if vv:poles.append((vv,i))
 return K,pre,base,H,poles
def test(S,R,A,C):
 K,pre,base,H,poles=setup(S,R,A,C)
 if not H:return "fixed",0
 if len(H)>1:
  r=F(-H[0],H[1])
  if r.denominator==1 and int(r) in (V[i][0]+m*V[i][1] for i in K):
   v="int"
  else:v="ext"
 else:v="generic"
 data=[]
 for i,(p,k) in enumerate(poles):
  P=poly(pre,p)
  for q,Q,j in data:
   if q==p: continue
   L=[bez(x,y)//b for x,y,b in zip(P,Q,base)]
   if not any(L):continue
   g=interp(L,Ts[0])
   h=V[k][0]+m*V[k][1];l=V[j][0]+m*V[j][1]
   if len(H)>1:
    while not at(g,r):g=[int(x) for x in div(g,r)]
   for u in (h,l):
    while not at(g,u):g=div(g,u)
   if not sturm(g,-m-1,6*m+1):return "tangent",v
  data.append((p,P,k))
 return "survives",v
if __name__=="__main__":
 count=Counter();t=monotonic()
 for S,R,A,C in candidates2():
  x,y=test(S,R,A,C);count[x,y]+=1
  if x=="survives":print("S",y,S,flush=True)
 print(count,monotonic()-t)
