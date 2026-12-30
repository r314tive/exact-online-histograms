exec(open('odd3.py').read().split("if __name__")[0])
def covered2(q,n,samples=10,detail=False):
 # a=(1,-q,...,-q), n signs -q
 for sign in [1,-1]:
  maxt=6/q if sign>0 else 6
  for t in sorted(set([maxt]+[v for v in [C,C/q] if v<maxt])):
   optsP=[2 if sign>0 else 0] if t>C else [0,1,2]
   opts=[(0,0) if sign>0 else (0,n)] if t*q>C+1e-10 else [(k,l) for k in range(n+1) for l in range(n-k+1)]
   for j in range(1,samples+1):
    p=t*j/samples; vs=roots(sign*p);ws=roots(-sign*p*q)
    for i in optsP:
     for k,l in opts:
      d=i+k+2*l-3
      if not d:
       d=sign*(1-3*(i==1)-q*(n-3*k))
       if abs(d)<1e-10:continue
      value=vs[i]+(n-k-l)*ws[0]+k*ws[1]+l*ws[2]-3
      if abs(value)<1e-11 or d*value<0:
       if detail:print('found',sign,p,(i,k,l),d,value)
       return True
 return False
if __name__=="__main__":
 for n in range(3,25):
  print(n, [q for q in range(1,65) if not covered2(q/1000,n,3)])
