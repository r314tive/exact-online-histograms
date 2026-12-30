"""Sparse integer row operations for homogeneous equations and their consequences."""
from collections import Counter
from math import gcd,lcm
def normalize(r):
    a=lcm(*(x.denominator for x in r.values()))
    v={k:int(x*a) for k,x in r.items() if x}
    d=gcd(*v.values())
    if d>1:v={k:x//d for k,x in v.items()}
    return v
class Basis:
    def __init__(self):
        self.by={}
        self.pos={}
    def reduce(self,r):
        v=normalize(r)
        while True:
            p=min((k for k in v if k in self.by),key=self.pos.__getitem__,default=None)
            if p is None:return v
            u=self.by[p]
            a,b=u[p],v[p]
            d=gcd(a,b);a//=d;b//=d
            if a!=1:v={k:x*a for k,x in v.items()}
            for k,x in u.items():
                t=v.get(k,0)-b*x
                if t:v[k]=t
                elif k in v:del v[k]
            if a!=1 and v:
                d=gcd(*v.values())
                if d>1:v={k:x//d for k,x in v.items()}
    def fill(self,rows,ignore=()):
        count=Counter(k for r in rows for k in r)
        for r in sorted(rows,key=len):
            v=self.reduce(r)
            if v:
                x=min((k for k in v if k not in ignore),key=lambda j:(count[j],abs(v[j]),j))
                self.pos[x]=len(self.by)
                self.by[x]=v
        return len(self.by)
