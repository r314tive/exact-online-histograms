exec(open('holes.py').read().rsplit("if __name__",1)[0])
def alt(D):
 M=D-2
 for e in (1,-1):
  for i,j in product(range(M+int(e<0)),range(int(e<0),M+int(e<0))):
   k=D-e-i-j
   if not 0<=k<=M+1 or not 0<=k+e<=M+1:continue
   v=(i,j,k);s=((-1)**(i+j),-(-1)**(i+k))
   rows=[]
   for ix in range(3):
    p=tuple(c+e*(h==ix) for h,c in enumerate(v))
    q=p[1:]+(D-1,)
    if p[0]==-1:rows.append((-1,0,0));continue
    if 0 in q:row=tuple((1 if h==ix else -1)*int(b==0) for h,b in enumerate(q))
    else:row=tuple((1 if h==ix else -1)*comb(M+int(h==2),c)*q[(h+1)%3]*q[(h+2)%3] for h,c in enumerate(p))
    rows.append(row)
   yield s,e,v,rows
if __name__=="__main__":
 for D in (8,10,12):
  for s in product((1,-1),repeat=2):
   r=holes(D,s,[u[1:] for u in alt(D) if u[0]==s]);print(D,s,*r[:3],r[-1][:8])
