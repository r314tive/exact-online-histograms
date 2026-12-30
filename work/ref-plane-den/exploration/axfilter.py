exec(open('verify_lower.py').read().split('def pieces')[0])
exec(open('edge.py').read().split('def sign')[0])
def missax(D,R,t,axis):
 for k in range(D):
  B=[-t.numerator*x for x in pol(range(D))]
  df=prod(k-i for i in range(D) if i!=k)
  for (x,y),w in R.items():
   if axis:x,y=y,x
   if y!=k:continue
   for j,z in enumerate(pol(i for i in range(D) if i!=x)):B[j]+=z*w*df*t.denominator
  if has(B,range(D),D+2-k):return False
 return True
if __name__=="__main__":
 for D in (4,):
  cand=[]
  for R in arrays(D):
   if any(missax(D,R,F(t),axis) for t in (F(1,100),F(-1,100),0,1,-1,2,-2,3,-3,4,-4,6,-6,8,-8,12,-12,24,-24) for axis in (0,1)):continue
   cand.append(R)
  print(len(cand))
  for R in cand:print(R)
