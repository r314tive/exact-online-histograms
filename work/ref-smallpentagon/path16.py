exec(open('verify.py').read().rsplit("if __name__",1)[0])
def cert(e,h,d,r,A,S=32):
 L=bound(r);D=I(d);a0=I(A,1)
 tiny=F(1,1000)
 def core(j,x,y,w,z):
  h0,h1,h2,h3,h4=H([one,y,w,z,x],h)
  tau=(h0-x*h3)/(a0-x*J) if j==0 else (h4-y*h1)/(a0-y*J)
  b=e*(J*tau-h2);c=e*(J*tau-h0);f=e*(J*tau-h3);g=e*(J*tau-h1)
  return tau,b,c,f,g
 def inside(u):return L.a<u.a and u.b<L.b
 # Incoming. y,w,z outputs never clipped after iterating bounds assuming only fixed point.
 for x in I(d,1).part(S):
  for y in L.part(4):
   w=z=L
   for _ in range(4):
    tau,b,c,f,g=core(4,x,y,w,z)
    w=w.meet(I.int_(min(L.b,max(L.a,(c/x).a)),min(L.b,max(L.a,(c/x).b))))
    z=z.meet(g)
   assert tau.pos() and inside(b/x) and inside(c/x) and inside(g),('in',x,y,w,z,tau,b/x,c/x,g)
 # Vertex. Both tau alternatives used.
 for y in L.part(S):
  w=z=L
  for _ in range(4):
   ai=core(4,D,y,w,z);ao=core(0,D,y,w,z)
   tau,b,g=(ai[i].hull(ao[i]) for i in [0,1,4])
   h0=H([one,y,w,z,D],h)[0]
   w=w.meet(e*(tau*J-h0)/D)
   z=z.meet(g)
  assert tau.pos() and inside(b/D) and inside(e*(tau*J-h0)/D) and inside(g),('join',y,tau,b/D,e*(tau*J-h0)/D,g)
 # outgoing, no clipping at fixed point.
 for x in L.part(8):
  for y in I(-r,1).part(S):
   w=z=L
   for _ in range(4):
    tau,b,c,f,g=core(0,x,y,w,z)
    w=w.meet(f)
    z=z.meet(g)
   assert inside(f) and inside(g) and b.hi()<d,('off',x,y,f,g,b)
   if y.lo()<=tiny:
    assert (b/D).lo()>tiny,('tiny',x,y,b/D,tau)
   if y.hi()>tiny:
    assert tau.pos() and b.lo()>-r*max(y.lo(),tiny),('x-',x,y,b,tau)
   if y.hi()>=r and x.contains(D):
    # t=0 upper cap interpolation.
    tau,b,c,f,g=core(0,D,y,w,z)
    assert (b/D).hi()<max(r,y.lo()),('cap',x,y,b/D)
 # Midpoint both choices, any blend.
 for x in L.part(8):
  tau,b,c,f,g=core(0,x,one,L,L)
  assert tau.pos() and inside(f) and inside(g) and inside(b),('mid',x,tau,b,f,g)
  tau,b,c,f,g=core(4,one,x,L,L)
  assert tau.pos() and inside(c) and inside(g) and inside(b),('mid2',x,tau,b,c,g)
 print('Maps pass')
if __name__=='__main__':
 T=[180607,139792,174547,145631,359423]
 e,h=formula([2,2,3,2,7],[7,3,2,3,1],T)
 for d,r,A in [(155,170,445),(160,170,440),(165,175,440),(170,180,430),(155,160,450),(150,155,450)]:
  print(d,r,A)
  try:cert(e,h,F(d,1000),F(r,1000),F(A,1000),96)
  except Exception as x: print("err",x)
