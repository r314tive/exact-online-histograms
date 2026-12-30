exec(open('bool_mask.py').read().split("if __name__=='__main__':")[0])
def contrib(k):
 a,b,c,d,e=[2*i-1 for i in bits(k)]
 return [a,b,-c,-e,-a*b,2*a*d,b*c,b*e,-c*d,-c*e,-d*e,-4*a,-4*c,-4*d]
def show(k,i):
 names="a b c e ab ad bc be cd ce de aS cS dS".split()
 return ' '.join((('+' if v>0 else '-')+(str(abs(v)) if abs(v)>1 else '')+names[j]) for j,v in enumerate([(x-y)//2 for x,y in zip(contrib(k),contrib(i))]) if v)
if __name__=='__main__':
 for i in (3,5,6,7,15,21,23,24):
  print(22,i,show(22,i))
