exec(open('cover.py').read().rsplit("if __name__",1)[0].replace('for i,j in product(range(int(e<0),M+int(e<0)),repeat=2):','for i,j in product(cands(D,e),repeat=2):\n   if not 0<=i<=M or not 0<=i+e<=M or not 0<=j<=M or not 0<=j+e<=M: continue').replace("exec(open('cells.py').read().rsplit(\"if __name__\",1)[0])",open('cells.py').read().rsplit("if __name__",1)[0].replace('for i,j in product(range(int(e<0),M+int(e<0)),repeat=2):','for i,j in product(cands(D,e),repeat=2):\n   if not 0<=i<=M or not 0<=i+e<=M or not 0<=j<=M or not 0<=j+e<=M: continue')))
def cands(D,e):
 return sorted(set(range(0,7))|set(range(D//3-4,D//3+6))|set(range(D-7,D)))
if __name__=="__main__":
 for D in (10,12,16,20,30,40,50,100,200,300,400,500,700,850,1000):
  for s in ((1,1),(-1,1)):
   t=monotonic();print(D,s,check(D,s),monotonic()-t,flush=True)
