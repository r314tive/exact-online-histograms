exec(open('verify.py').read().rsplit("if __name__",1)[0])
def refined(e,h,d,A,S):
 L=bound(d);x=I(d);a0=I(A,1)
 for j in (0,4):
  y,w,z=L,L,L
  for k in range(5):
   h0,h1,h2,h3,h4=H([one,y,w,z,x],h)
   tau=(h0-x*h3)/(a0-x*J) if j==0 else (h4-y*h1)/(a0-y*J)
   y=y.meet(e*(tau*J-h2)/x)
   w=w.meet(e*(tau*J-h0)/x if j==4 else e*(tau*J-h3))
   if j==4:w=w.meet(I((e*(tau*J-h3)).lo(),1))
   z=z.meet(e*(tau*J-h1))
  print('Endpoint',j,'y,w,z',y,w,z)
  segments=[]
  for yi in y.part(S):
   h0,h1,h2,h3,h4=H([one,yi,w,z,x],h)
   tau=(h0-x*h3)/(a0-x*J) if j==0 else (h4-yi*h1)/(a0-yi*J)
   fixed=e*(tau*J-h2)/x
   if fixed.a>yi.b or fixed.b<yi.a:continue
   R=(h0-x*h3)/(h4-yi*h1)
   assert R.pos() and yi.pos()
   segments.append((yi,R))
  print('segments',segments[0],segments[-1])
  if j==0:
   lower=min((-yi+(one-x)/R).lo() for yi,R in segments)
   print('Backward first lower bound',float(lower))
   print('Backward second lower bound',float(min((yi+(lower-x)/R).lo() for yi,R in segments)))
  else:
   def propagate(U3,U4,L4,cycles=5,U2=1,L2=-1):
    U=[F(1),F(1),U2,U3,U4]
    L=[F(1),-1,L2,-1,L4]
    for _ in range(cycles):
     for i in range(4):
      if L[i]<A:break
      L[i+1]=max(L[i+1],min((x*L[i-1]+R*(L[i]-yi*U[(i+2)%5])).lo() for yi,R in segments))
    print("bounds",*map(float,U[3:]),*map(float,L))
    return L
   for r in range(-2,2):
    for i in [F(1,2),F(55,100),F(6,10),F(1)]:propagate(A,F(r+1,2),F(r,2),1,i,-1 if i<=F(1,2) else (i-F(1,20) if i<1 else F(6,10)))
   propagate(1,1,F(2,10),4);propagate(F(53,100),1,F(2,10),4);propagate(1,F(42,100),F(2,10),4)
   return
   for u in [F(1,2),F(49,100),F(48,100),F(47,100)]:
    propagate(1,u,F(35,100))
   for b3 in [F(58,100),F(6,10),F(62,100)]:
    propagate(b3,1,F(35,100))
   pred=F(-1)
   for iteration in range(4):
    vals=[pred,F(1)]
    for k in range(4):
     old,cur=vals[-2:]
     nxt=min((x*old+R*(cur-yi)).lo() for yi,R in segments)
     vals.append(nxt)
    print('Forward lower bounds',iteration+1,*map(float,vals))
    pred=vals[-1]
   for pred in [-1,0]:
    vals=[pred,F(1)]
    for k in range(4):
     old,cur=vals[-2:]
     nxt=min((x*old+R*(cur-yi*(0 if pred==-1 and k==2 else 1))).lo() for yi,R in segments)
     vals.append(nxt)
    print('Tighter',pred,*map(float,vals))
   return min(vals[1:])
if __name__=='__main__':
 T=[180607,139792,174547,145631,359423]
 e,h=formula([2,2,3,2,7],[7,3,2,3,1],T)
 for d,A in [(150,440)]:
  print(d,A);refined(e,h,F(d,1000),F(A,1000),128)
