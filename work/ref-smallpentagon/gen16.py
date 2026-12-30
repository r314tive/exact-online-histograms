a=open('verify.py').read().split("def path")[0]
b=open('path16.py').read().split("def cert")[1].split("if __name__")[0]
b=b.replace("w=w.meet(I.int_(min(L.b,max(L.a,(c/x).a)),min(L.b,max(L.a,(c/x).b))))","w=w.meet(I.int_(min(L.b,max(L.a,(c/x).a)),min(L.b,max(L.a,(c/x).b))))")
b=b.replace("def inside(u):return L.a<u.a and u.b<L.b","""def inside(u):return L.a<u.a and u.b<L.b
 def sat(u):return I.int_(min(L.b,max(L.a,u.a)),min(L.b,max(L.a,u.b)))""")
b=b.replace("w=w.meet(I.int_(min(L.b,max(L.a,(c/x).a)),min(L.b,max(L.a,(c/x).b))))","w=w.meet(sat(c/x))")
b=b.replace("z=z.meet(g)","z=z.meet(sat(g))").replace("w=w.meet(f)","w=w.meet(sat(f))")
b=b.replace("w=w.meet(e*(tau*J-h0)/D)","w=w.meet(sat(e*(tau*J-h0)/D))")
b=b.replace(" # Vertex. Both tau alternatives used."," # Vertex. Both tau alternatives used.")
c=open('verify17.py').read().split("def endpoints")[1].split("   def propagate")[0]
c=c.replace("   z=z.meet(e*(tau*J-h1))","   if j==4:w=w.meet(I((e*(tau*J-h3)).lo(),1))\n   z=z.meet(e*(tau*J-h1))")
d='''   def update(U3,U4,L4,L3,cycles):
    U=[F(1)]*3+[U3,U4]
    L=[F(1),-1,-1,L3,L4]
    for _ in range(cycles):
     for i in range(4):
      if L[i]<A:break
      L[i+1]=max(L[i+1],min((x*L[i-1]+R*(L[i]-yi*U[(i+2)%5])).lo() for yi,R in segments))
      if L[i+1]>U[i+1]:break
     if any(a>b for a,b in zip(L,U)):break
    print('Bounds for a3 <=',float(U3),'and a4 in',float(L4),float(U4),':',*map(float,L))
    return L
   for k in range(-2,2):
    assert update(A,F(k+1,2),F(k,2),-1,1)[3]>A
   L=update(1,1,-1,A,5)
   assert all(L[i]>=A for i in range(4))
   return L
def positive(e,h,L):
 from math import prod
 # p_i = 1/(a_{i-1}a_i), b_j = a_j/prod(a). Bound p_k p_l / b_j after cancellation.
 def ratio(j,k,l):
  den=[j,k,(k-1)%5,l,(l-1)%5]
  return prod(1 if den.count(i)==0 else F(L[i])**(1-den.count(i)) for i in range(5))
 C=[]
 for j in range(5):
  pairs=[((j+i)%5,(j+i+t)%5) for t in (0,1) for i in range(5)]
  P=sum(max(0,x.hi())*ratio(j,k,l) for x,(k,l) in zip(h,pairs))
  M=sum(max(0,-x.lo())*ratio(j,k,l) for x,(k,l) in zip(h,pairs))
  C.append((2*e.hi()*P,2*e.hi()*M))
 assert all(u<1 for u,v in C)
 for i,(u,v) in enumerate(C):
  r=prod(1+C[(i+j)%5][1] for j in (1,2,3))/((1-u)*(1-C[(i-1)%5][0]))
  print('Positive box',i,float(u),float(v),float(r))
  assert r<2
if __name__=='__main__':
 assert __debug__
 print(system(),release(),machine(),sys.version)
 A=[2,2,3,2,7];B=[7,3,2,3,1]
 T=[180607,139792,174547,145631,359423]
 d=F(15,100); threshold=F(44,100)
 print('A, B, Q',A,B,sum(A),'T',T,'d',d,'threshold',threshold)
 assert min(T)>d*(sum(T)-min(T))
 e,h=formula(A,B,T)
 path(e,h,d,d,threshold,128)
 L=endpoints(e,h,d,threshold,256)
 positive(e,h,L)
 print('PASS')
'''
open('verify16.py','w').write(a+'def path'+b+'def endpoints'+c+d)
