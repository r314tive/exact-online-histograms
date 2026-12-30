"""Ordered field Q(sqrt(M)), adapted from the earlier confined188/field.py.
One instance per non-square positive radicand. Encode a+b sqrt(M) as a~b.
"""
from fractions import Fraction as F
from functools import total_ordering,cache
from math import isqrt
@cache
def extension(M):
    assert isinstance(M,int) and isqrt(M)**2<M
    @total_ordering
    class Q:
        __slots__=('a','b')
        def __init__(self,a=0,b=None):
            if b is not None:self.a,self.b=F(a),F(b)
            elif isinstance(a,Q):self.a,self.b=a.a,a.b
            elif isinstance(a,str)and '~' in a:self.a,self.b=map(F,a.split('~'))
            else:self.a,self.b=F(a),F()
        def __str__(self):return str(self.a)+('~'+str(self.b)if self.b else '')
        __repr__=__str__
        def __bool__(self):return bool(self.a or self.b)
        def __hash__(self):return hash((self.a,self.b)) if self.b else hash(self.a)
        def __eq__(self,x):
            if isinstance(x,Q):return self.a==x.a and self.b==x.b
            return not self.b and self.a==x
        def __lt__(self,x):
            v=x-self;a,b=v.a,v.b
            if not b:return a>0
            if not a:return b>0
            if (b>0)==(a>0):return b>0
            return (a>0)==(a*a>M*b*b)
        def __neg__(self):return Q(-self.a,-self.b)
        def __abs__(self):return self if self>=0 else -self
        def __add__(self,x):
            if not isinstance(x,Q):return Q(self.a+x,self.b)
            return Q(self.a+x.a,self.b+x.b)
        __radd__=__add__
        def __sub__(self,x):return self+(-x)
        def __rsub__(self,x):return x+(-self)
        def __mul__(self,x):
            if not isinstance(x,Q):return Q(self.a*x,self.b*x)
            return Q(self.a*x.a+M*self.b*x.b,self.a*x.b+self.b*x.a)
        __rmul__=__mul__
        def __truediv__(self,x):
            if isinstance(x,Q):return self*Q(x.a,-x.b)/(x.a*x.a-M*x.b*x.b)
            return Q(self.a/x,self.b/x)
        def __rtruediv__(self,x):return Q(x)/self
        def __pow__(self,n):
            if n<0:return 1/(self**(-n))
            return Q(1) if not n else self*(self**(n-1))
    return Q
