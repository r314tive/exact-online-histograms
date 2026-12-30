"""Exact interpolation for width 188 past h. No numeric root finding.

A cap is rational or the named endpoint Bb or Bt. Each exported table
lives in one field. Write a+b*sqrt(m) as a~b, with rational a and b.
The CLI prints m on stderr. A rational uses just a. m=0 indicates Q.
The separate integer-pair checker radical.py needs the same m.
"""
from copy import deepcopy
from fractions import Fraction as Q
from functools import total_ordering, lru_cache
from math import isqrt, prod
from pathlib import Path
import gzip, json, os, runpy
if not __debug__:raise SystemExit('use python3 -IBS')
here=Path(__file__).resolve().parent
U=here.parent
arc=runpy.run_path(str(U/'limit188'/'arc.py'))

@total_ordering
class Surd:
    """Return a Fraction for a rational result. Refuse mixed fields."""
    __slots__=('a','b','m')
    def __new__(cls,a,b,m):
        a,b=Q(a),Q(b)
        if type(m)is not int or m<0:raise ValueError('radicand')
        if not b:return a
        if not m:raise ValueError('quadratic coefficient in a rational table')
        t=isqrt(m)
        if t*t==m:return a+b*t
        obj=object.__new__(cls)
        for k,v in zip(cls.__slots__,(a,b,m)):object.__setattr__(obj,k,v)
        return obj
    def __setattr__(self,n,v):raise AttributeError('immutable')
    def __str__(self):return str(self.a)+'~'+str(self.b)
    __repr__=__str__
    def __hash__(self):return hash((self.a,self.b,self.m))
    def __eq__(self,v):return isinstance(v,Surd)and (self.m,self.a,self.b)==(v.m,v.a,v.b)
    def __lt__(self,v):
        x=v-self
        if isinstance(x,Q):return x>0
        if x.b>0:return x.a>=0 or x.a**2 < x.m*x.b**2
        return x.a>0 and x.a**2 > x.m*x.b**2
    def __neg__(self):return Surd(-self.a,-self.b,self.m)
    def __abs__(self):return self if self>0 else -self
    def pair(self,v):
        if isinstance(v,Surd):
            if self.m!=v.m:raise ValueError('mixed quadratic fields')
            return v.a,v.b
        if type(v) is int or isinstance(v,Q):return Q(v),Q()
        raise TypeError('exact values only')
    def __add__(self,v):
        if type(v)is int or isinstance(v,Q):return Surd(self.a+v,self.b,self.m)
        a,b=self.pair(v)
        return Surd(self.a+a,self.b+b,self.m)
    __radd__=__add__
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return (-self)+v
    def __mul__(self,v):
        if type(v)is int or isinstance(v,Q):return Surd(v*self.a,v*self.b,self.m)
        a,b=self.pair(v)
        return Surd(self.a*a+self.m*self.b*b,self.b*a+self.a*b,self.m)
    __rmul__=__mul__
    def inverse(self):
        den=self.a**2-self.m*self.b**2
        return Surd(self.a/den,-self.b/den,self.m)
    def __truediv__(self,v):
        if type(v)is int or isinstance(v,Q):return Surd(self.a/v,self.b/v,self.m)
        if not isinstance(v,Surd):raise TypeError('exact values only')
        return self*v.inverse()
    def __rtruediv__(self,v):return v*self.inverse()
    def __pow__(self,n):
        if type(n)is not int:raise TypeError('integer exponent required')
        if n<0:return self.inverse()**(-n)
        y=Q(1)
        for i in range(n):y=y*self
        return y

def parse(x,m):
    if isinstance(x,Q)or type(x)is int:return Q(x)
    a,sep,b=x.partition('~')
    v=Surd(a,b,m)if sep else Q(a)
    if str(v)!=x:raise ValueError('noncanonical coefficient')
    return v

def sqrt(m):return Surd(0,1,m)
def Phi(d):return 59401*d*d+103706*d-7884675
def cap(d):return 3/(150-4*d)
def from_D(t):return t*(7*t-64)/(t-4)
da=Q(2355,232)
db=(202*sqrt(11544121)-51853)/59401
zb=(2861+sqrt(11544121))/622
zt=(1175+sqrt(916369))/208
dt=from_D(zt)
Bb=cap(db)
Bt=cap(dt)
assert Phi(db)==0 and from_D(zb)==db
assert 104*zt**2-1175*zt+1116==0 and dt==(8531-2*sqrt(916369))/520

def grid(a,b,n):return tuple(a+(b-a)*i/n for i in range(n+1))
nodes={
  'long':('read-root8',grid(Q(661,500),Q(1856,1365),7)),
  'd34425_3217':('read-root8',grid(da,Q(34425,3217),3)[:3]+(Q(32,3),)),
  'third':('read-root8',grid(Q(50311,5000),Q(956,95),8)),
  'arc':('next-root8',grid(Q(956,95),Q(476,47),8)),
  'extra':('next-root8',grid(Q(476,47),Q(2029,200),8)),
  'free':('critic-f',grid(Q(2029,200),Q(132,13),8)),
  'wide':('beyond-t',grid(Q(132,13),Q(10251305,10**6),8))}
def scales(name,x):
    if name=='long':
        g=214*x-86*x*x
        H=330*x*x+Q(213,2)*x+540
        d,D=(645*x*x+426*x-432)/g,H/g
        M=d+Q(15,2)
        B=x*g*H
        Z=x*B
    elif name=='d34425_3217':
        d=x
        Z=B=D=(191*x+2025)/404
        M=(135+d-4*D)/6
        H=D*M
    else:
        d=from_D(x)
        D=x
        M=(135+d-4*D)/6
        H=x*(x-4)**2*M
        B=(x-4)*H
        Z=(x-4)*B
    T=[d,d,d]
    if name=='free':T[0]-=Q(1,5)
    if name=='wide':T[2]=(2*D+d)/3
    mass={170:(4*D-d)/3,168:45-M,167:Q(75,2)-d+(Q(13,20) if name=='wide' else 0)}
    for i,w in zip((175,180,185),T,strict=True):
        mass[i]=w
        mass[i-3]=Q(75,2)-w
    costs={i:(H if i>=186 else B*mass.get(i,1))for i in range(166,188)}
    assert Z>0 and min(costs.values())>0
    return d,D,Z,costs

def options(d):
    """d rational or one of the two named quadratic knots. h is separate."""
    if d==db:return 'd34425_3217',d,zb
    if d==dt:return 'wide',zt,zt
    if not isinstance(d,Q)or d<=9 or 22*d*d-161*d-450<=0 or d>dt:
        raise ValueError('outside the interpolation range')
    n,m=d.numerator,d.denominator
    if d<=da:
        v=214*n-426*m
        u=645*m+86*n
        x=(v+sqrt(v*v+1728*m*u))/(2*u)
        name='long'
        D=scales(name,x)[1]
        assert (172*D-106*d-135)*(5*d+4*D-18)==1944*(d+Q(15,2))
    elif Phi(d)<0:
        name='d34425_3217'
        x=d
        D=(191*x+2025)/404
    else:
        v=n+64*m
        D=x=(v+sqrt(v*v-112*n*m))/(14*m)
        assert from_D(x)==d
        name=next(k for k in ('third','arc','extra','free','wide')
                  if k=='wide' or x<=nodes[k][1][-1])
    assert scales(name,x)[:2]==(d,D)
    return name,x,D

def unique(pairs):
    out=dict(pairs)
    if len(out)!=len(pairs):raise ValueError('duplicate key')
    return out

@lru_cache(maxsize=2)
def source(name):
    folder,xx=nodes[name]
    rows=[]
    for i,x in enumerate(xx):
        path=U/folder/(name+'-'+str(i)+'.json.gz')
        obj,axes=json.loads(gzip.decompress(path.read_bytes()),object_pairs_hook=unique)
        assert all(t==1 and l>=166 for t,l,c,j,*v in axes)
        rows.append(arc['decode'](obj,axes))
    return rows

def weights(xx,x,den,target):
    # For polynomial values p(v) = den(v)*coordinate(v) use Lagrange
    # interpolation on p before undoing the scale factor at x.
    result=tuple((d/target)*prod((x-u)/(v-u) for u in xx if u!=v)
                 for v,d in zip(xx,den,strict=True))
    assert sum(result)==1
    return result
def dot(coeff,v):
    if all(x==v[0]for x in v):return v[0]
    return sum((a*x for a,x in zip(coeff,v,strict=True)if x),Q())

def interpolate(name,x):
    data=source(name)
    xx=nodes[name][1]
    d,D,Z,E=scales(name,x)
    scale=[scales(name,v)for v in xx]
    wz=weights(xx,x,[z for _,_,z,_ in scale],Z)
    doc=deepcopy(data[0][0])
    _,mid,last=doc['layers']
    for row in mid:
        row['next_skip']={}
        row['next_read']=[{} for _ in range(5)]
    axes=[]
    for i in range(188):
        cols=[col[i]for _,col,_ in data]
        for s,c in sorted(set().union(*cols)):
            p=dot(wz,[col.get((s,c),Q())for col in cols])
            assert 0<=p<=1
            if p:
                target=mid[s]['next_skip']if c<0 else mid[s]['next_read'][c]
                target[str(i)]=str(p)
        if i<166:continue
        w=weights(xx,x,[e[i]for _,_,_,e in scale],E[i])
        laws=[law[i]for _,_,law in data]
        last[i]={'skip':{},'read':[{}for _ in range(5)]}
        for c,j in sorted(set().union(*laws)):
            values=[law.get((c,j),arc['zero'])for law in laws]
            h,*a=(dot(w,t)for t in zip(*values,strict=True))
            assert not sum(a[:4])and not sum(a[4:])
            assert h+min(a[:4])+min(a[4:])>=0 and h+max(a[:4])+max(a[4:])<=1
            if h:
                key=last[i]['skip']if c<0 else last[i]['read'][c]
                key[str(j)]=str(h)
            if any(a):axes.append([1,i,c,j,*map(str,a)])
    if x in xx:assert arc['decode'](doc,axes)==data[xx.index(x)]
    return doc,axes

def apply(doc,axes,m):
    def num(x):return parse(x,m)
    terms=tuple((i,c,str(j),tuple(map(num,v)))for t,i,c,j,*v in axes)
    def use(p,q):
        assert all(len(s)==4 and min(s)>=0 and sum(s)==1 for s in (p,q))
        obj=deepcopy(doc)
        for i,c,k,v in terms:
            row=obj['layers'][2][i]
            target=row['skip']if c<0 else row['read'][c]
            y=num(target.get(k,0))+sum((a*b for a,b in zip(v,p+q,strict=True)if a and b),Q())
            assert 0<=y<=1
            if y:target[k]=str(y)
            else:target.pop(k,None)
        return obj
    use.radicand=m
    use.num=num
    return use

def build(d):
    name,x,D=options(d)
    return apply(*interpolate(name,x),getattr(x,'m',0))
