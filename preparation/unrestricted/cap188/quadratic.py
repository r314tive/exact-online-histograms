"""Ordered Q(d*) with d*=(161+sqrt(65521))/44. Fractions a|b denote a+b d*."""
from fractions import Fraction as F
from math import lcm
from functools import total_ordering
@total_ordering
class Q:
    __slots__=('a','b')
    def __init__(self,x=0,y=None):
        if y is not None:
            v=Q(x)/y
            self.a,self.b=v.a,v.b
        elif isinstance(x,Q):
            self.a,self.b=x.a,x.b
        elif isinstance(x,str) and '|' in x:
            self.a,self.b=map(F,x.split('|'))
        else:
            self.a,self.b=F(x),F(0)
    @classmethod
    def make(cls,a,b):
        z=cls.__new__(cls)
        z.a,z.b=a,b
        return z
    def __add__(self,z):
        if isinstance(z,Q):return Q.make(self.a+z.a,self.b+z.b)
        return Q.make(self.a+z,self.b)
    __radd__=__add__
    def __sub__(self,z):
        if isinstance(z,Q):return Q.make(self.a-z.a,self.b-z.b)
        return Q.make(self.a-z,self.b)
    def __rsub__(self,z):return Q.make(z-self.a,-self.b)
    def __neg__(self):return Q.make(-self.a,-self.b)
    def __mul__(self,z):
        if isinstance(z,Q):
            if not z.b:return self*z.a
            if not self.b:return z*self.a
            c=self.b*z.b/22
            return Q.make(self.a*z.a+450*c,self.a*z.b+self.b*z.a+161*c)
        return Q.make(self.a*z,self.b*z)
    __rmul__=__mul__
    def inv(self):
        if not self.b:return Q.make(1/self.a,F(0))
        c=self.a+self.b*161/22
        d=self.a*c-self.b*self.b*450/22
        return Q.make(c/d,-self.b/d)
    def __truediv__(self,z):
        if isinstance(z,Q):return self*z.inv()
        return Q.make(self.a/z,self.b/z)
    def __rtruediv__(self,z):return self.inv()*z
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,z):
        if isinstance(z,Q):return self.a==z.a and self.b==z.b
        return not self.b and self.a==z
    def __hash__(self):return hash((self.a,self.b)) if self.b else hash(self.a)
    def __lt__(self,z):
        q=self-z
        if not q.b:return q.a<0
        a,b=q.a*44+161*q.b,q.b
        if b>0:return a<0 and a*a>65521*b*b
        return a<=0 or a*a<65521*b*b
    def __abs__(self):return -self if self<0 else self
    def __str__(self):return str(self.a)+('|'+str(self.b) if self.b else '')
    def __repr__(self):return 'Q('+repr(str(self))+')'
    @property
    def denominator(self):return lcm(self.a.denominator,self.b.denominator)
    @property
    def numerator(self):
        den=self.denominator
        if not self.b:return self.a.numerator
        return Q.make(self.a*den,self.b*den)
    def as_integer_ratio(self):
        assert not self.b
        return self.a.as_integer_ratio()
    def __float__(self):return float(self.a)+float(self.b)*((161+65521**.5)/44)
Dstar=Q('0|1')
assert 22*Dstar*Dstar-161*Dstar-450==0 and Q('9.47660685')<Dstar<Q('9.47660686')
Sstar=12/Dstar-1
Tstar=(33*Dstar-180)/(Dstar*(2*Dstar+15))
