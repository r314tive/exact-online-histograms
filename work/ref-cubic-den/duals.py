exec(open('ref-cubic-den/newton.py').read().replace("if __name__=='__main__':","if False:"))
def dual(n,r):
 x=candidate(n,r); y=constraints(n,r,x)
 A=[]
 for j in range(3):
  w=x[:];h=(abs(w[j]) or 1)*1e-7;w[j]+=h
  A.append([(a-b)/h for a,b in zip(constraints(n,r,w),y)])
 A=[v[:4] for v in A]
 W=solve([row[:3] for row in A],[-row[-1] for row in A])+[1]
 b,q,p,s,t=x[:5]; T=6/b
 l,m,v,o=W
 def F(c):return m*z(s*c)+v*z(T*c)-z(t*c)+l*L(6*c)
 def G(c):return F(c)-l*(1-M(6*c)+L(6*c))
 return x,T,F,G,W
if __name__=='__main__':
 for r in (18,18.3,18.4,18.5,19):
  x,T,F,G,W=dual(48,r)
  b,q,p,s,t=x[:5]
  print(x,W,F(p),F(q),F(q)-F(p))
  if r==18.4:
   for c in [p,0,q,b]+[i*b/24 for i in range(-1,25)]:
    print('c %6.4f F %8.6f G %8.6f dF %8.6f dG %8.6f'%(c,F(c),G(c),(F(c+1e-7)-F(c))/1e-7,(G(c+1e-7)-G(c))/1e-7))
