"""Re-run the same analytic inequalities with independent Fraction-based interval arithmetic and partitions."""
from fractions import Fraction as F
def interval_new():
 return '''scale=1
class I:
 def __init__(s,a,b=None):
  if isinstance(a,I):
   s.a,s.b=a.a,a.b;return
  s.a=F(F(a)*10**13//1,10**13);s.b=F(-(-F(a if b is None else b)*10**13//1),10**13)
  assert s.a<=s.b
 @classmethod
 def int_(cls,a,b):return cls(a,b)
 def __neg__(s):return I(-s.b,-s.a)
 def __add__(s,x):
  x=I(x);return I(s.a+x.a,s.b+x.b)
 __radd__=__add__
 def __sub__(s,x):return s+(-I(x))
 def __rsub__(s,x):return (-s)+x
 def __mul__(s,x):
  x=I(x);v=[a*b for a in [s.a,s.b] for b in [x.a,x.b]]
  return I(min(v),max(v))
 __rmul__=__mul__
 def sq(s):
  v=s*s;return I(max(F(0),v.a),v.b)
 def __truediv__(s,x):
  x=I(x);assert x.a>0
  return s*I(1/x.b,1/x.a)
 def __repr__(s):return '[%g,%g]'%(s.a,s.b)
 def contains(s,x):return s.a<=x.a and s.b>=x.b
 def pos(s):return s.a>0
 def lo(s):return s.a
 def hi(s):return s.b
 def meet(s,x):return I(max(s.a,x.a),min(s.b,x.b))
 def hull(s,x):return I(min(s.a,x.a),max(s.b,x.b))
 def part(s,n):
  v=[s.a+((s.b-s.a)*i)/n for i in range(n+1)]
  return [I(a,b) for a,b in zip(v,v[1:])]
'''
s=open("verify16.py").read()
s=s.split("scale=10**10")[0]+interval_new()+"def bound"+s.split("def bound",1)[1]
s=s.replace("threshold,128","threshold,96").replace("threshold,256","threshold,197")
s=s.replace("path(e,h,d,d,threshold,96)","""# Deliberately enlarge coefficient error by rounding each coefficient both ways.
 def enlarge(v):
  return I(F(v.lo()*10**7//1,10**7),F(-(-v.hi()*10**7//1),10**7))
 e=enlarge(e);h=list(map(enlarge,h))
 path(e,h,d,d,threshold,96)""")
exec(s)
