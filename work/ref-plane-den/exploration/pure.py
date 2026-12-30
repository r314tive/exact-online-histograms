exec(open('holes.py').read().rsplit("if __name__",1)[0])
def extended(D):
 M=D-1
 for e in (1,-1):
  for i,j in product(range(M+1),repeat=2):
   k=D-e-i-j
   if not 0<=k<=M:continue
   v=(i,j,k);s=((-1)**(i+j),(-1)**(i+k))
   rows=[]
   for ix in range(3):
    p=tuple(c+e*(h==ix) for h,c in enumerate(v))
    if not 0<=p[ix]<=M:rows.append((-1,0,0));continue
    row=tuple((1 if h==ix else -1)*comb(M,c) for h,c in enumerate(p))
    rows.append(row)
   yield s,e,v,rows
if __name__=="__main__":
 for D in (5,7,9,11):
  for s in ((1,1),(-1,1)):
   r=holes(D,s,[u[1:] for u in extended(D) if u[0]==s]);print(D,s,*r[:3],r[-1][:16])
