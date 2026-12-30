"""A-B-C-D path with white A=4,C=1, black B=2,D=3."""
I=(1,2,3,4)
A=(0,*I)
graph={1:{2,3},2:{1,4},3:{1},4:{2}}
def toward(i,c):
 if c==0:c=1
 if i==c:return None
 seen={i}
 search=[(j,j) for j in graph[i]]
 while search:
  j,h=search.pop()
  if j==c:return h
  seen.add(j)
  search.extend((k,h) for k in graph[j]-seen)
 raise ValueError
def edge(i,j):return (0,0,*sorted(set(I)-{i,j}))
def force(av,M,m,U):
 rows=[]
 for i in I:
  for c in A:
   for j in graph[i]:
    val=m*int(toward(i,c)!=j)
    if c!=j:rows.append(({av[M(i)][c,edge(i,j)]:1},val,val))
   for j in set(I)-graph[i]-{i}:
    if c!=j:rows.append(({av[M(i)][c,edge(i,j)]:1},0,0))
 return rows
