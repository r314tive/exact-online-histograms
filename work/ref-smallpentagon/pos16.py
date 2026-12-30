exec(open('verify.py').read().rsplit("if __name__",1)[0])
def adaptive(e,h,L,U):
 from math import prod
 def ratio(j,k,l):
  den=[j,k,(k-1)%5,l,(l-1)%5]
  return prod(U[i]*1 if den.count(i)==0 else F(L[i])**(1-den.count(i)) for i in range(5))
 C=[]
 for j in range(5):
  pairs=[((j+i)%5,(j+i+t)%5) for t in (0,1) for i in range(5)]
  P=sum(max(0,x.hi())*ratio(j,k,l) for x,(k,l) in zip(h,pairs))
  M=sum(max(0,-x.lo())*ratio(j,k,l) for x,(k,l) in zip(h,pairs))
  C.append((e.hi()*P,e.hi()*M))
 w=F(2)
 return [(float(u),float(v),float(prod(1+w*C[(i+j)%5][1] for j in (1,2,3))/((1-w*u)*(1-w*C[(i-1)%5][0])))) for i,(u,v) in enumerate(C)]
if __name__=='__main__':
 T=[180607,139792,174547,145631,359423]
 e,h=formula([2,2,3,2,7],[7,3,2,3,1],T)
 for L0 in [[100,74,63,53,42],[100,74,63,50,38],[100,70,60,45,33]]:
  L=[F(i,100) for i in L0]
  print(L0,adaptive(e,h,L,[1]*5))
