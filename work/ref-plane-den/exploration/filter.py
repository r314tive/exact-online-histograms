exec(open('lower.py').read().rsplit("if __name__",1)[0])
def identify(D):
 ratios=[]
 for m in range(1,8):
  for j in range(1,m+1):
   if gcd(m,j)!=1:continue
   for s in (-1,1):
    ratios.append(F(s*m,j))
    if m!=j:ratios.append(F(s*j,m))
 for S in orbit(D):
  paths=[list(pieces(S,h)) for h in range(3)]
  if any(ismiss(p,r) for r in ratios for p in paths):continue
  bad=False
  for p in paths:
   R=set()
   for L,b,A,B in p:
    for t in L:
     H,G=trim(A[:]),trim(B[:])
     while len(H)>1 and len(G)>1 and not at(H,t) and not at(G,t): H,G=div(H,t),div(G,t)
     if at(H,t) and at(G,t):R.add(F(at(G,t),at(H,t)))
   if any(ismiss(p,r) for r in sorted(R)):
    bad=True;break
  if not bad:yield S
if __name__=="__main__":
 for D in (7,8,9):
  for S in identify(D):print(D,S,flush=True)
