exec(open('small_search.py').read().split("if __name__")[0])
def more(D,levels,limit=1):
 n=2; grid=list(product(*levels))
 bad=[v for v in grid if sum(v)>D+1];good=[v for v in grid if sum(v)<=D+1]
 rank=(D-1)*(D-2)//2
 if not 0<=rank+1-len(bad)<=len(good):return 0
 count=0;ok=0;both=0;solutions=0
 for rem in combinations(good,rank+1-len(bad)):
  U=rem+tuple(bad)
  R=[[x**a*y**b for x,y in U] for a in range(D-2) for b in range(D-2-a)]
  co=solve(R)
  if not co or not all(co):continue
  count+=1
  vals={v:(-1)**sum(levels[j].index(v[j]) for j in range(2))*c for v,c in zip(U,co)}
  def adjacent(v,j):
   r=levels[j].index(v[j])
   if r==D-1:return
   q=list(v);q[j]=levels[j][r+1]
   return tuple(q)
  edges=[[(v,adjacent(v,j)) for v in U if adjacent(v,j) in U and vals[v]*vals[adjacent(v,j)]<0 and sum(adjacent(v,j))<=D+2] for j in range(2)]
  if not all(edges):continue
  ok+=1
  def capacity(j,k):
   if k<0 or k==D-1:return 50
   return max(abs(prod(levels[j][k]+(levels[j][k+1]-levels[j][k])*i/32-x for x in levels[j])) for i in range(1,32))
  valid=True;show=[]
  for s in (1,-1):
   ab=[]
   for j in range(2):
    cand=[]
    for v,z in edges[j]:
     idx=levels[j].index(v[j]);r=levels[1-j].index(v[1-j])
     k=r if s*(-1)**idx==(-1)**r else r-1
     p=capacity(1-j,k)/capacity(j,idx)
     cand.append((p,v,z,idx,k))
    ab.append(max(cand))
   if ab[0][0]*ab[1][0]<.99999:valid=False;break
   show.append(ab)
  if valid:
   print("D",D,"levels",levels,"U",U,"weights",co,"edges",show)
   solutions+=1
   if solutions>=limit:return solutions
 #print("count",count,ok,solutions)
 return solutions
if __name__=="__main__":
 for D in (4,5):
  for X in combinations(range(D+3),D):
   if X[0]:continue
   for Y in combinations(range(D+3),D):
    if Y[0] or Y<X:continue
    more(D,[X,Y],1)
