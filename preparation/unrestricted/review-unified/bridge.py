"""Independent exact bridge from §2 to §10 before choosing t. No table of optimal samplers is used."""
import os,platform,re
from collections import Counter
from fractions import Fraction as Q
from decimal import Decimal as D,getcontext
from pathlib import Path
assert __debug__
print(platform.platform(),platform.machine(),platform.python_version(),(os.nice(0) if hasattr(os,'nice') else 'n/a'))
I={1,2,3,4}
def V(*x):return Counter({tuple(x):1})
def S(*args):
 c=Counter()
 for a in args:
  if isinstance(a,int):c[()]+=a
  else:c.update(a)
 return Counter({k:v for k,v in c.items() if v})
def neg(c):return Counter({k:-v for k,v in c.items()})
u=lambda s,a,p:V('u',s,a,p)
for r in I:
 J=I-{r}
 # H is stationary outside the root, G is completely free at the root.
 G=lambda s,a,p:V('G',s,a,p) if s==r else S(V('H',s,a),u(s,a,p))
 row=lambda s,p:S(*(G(s,b,p) for b in I-{s}),-12)
 col=lambda b,p:S(*(G(s,b,p) for s in I-{b}),-13+4*(b==p))
 edge=lambda s,b,p:S(G(s,b,p),G(b,s,p),-9+2*(p in (s,b)))
 unit=lambda s,p:S(V('A',s),*(u(s,b,p) for b in I-{s}),-3)
 A=S(*(V('A',s) for s in J),*(u(s,b,b) for s in J for b in I-{s}))
 E=lambda i,j:S(2,u(i,r,i),neg(u(i,r,j)))
 for j in J:
  lhs=S(*(E(i,j) for i in J-{j}),-3,neg(A))
  rhs=S(*(row(s,j)for s in I),*(neg(col(b,b))for b in I),
        *(neg(unit(s,j))for s in J),
        *(S(edge(r,i,i),neg(edge(r,i,j)))for i in J-{j}))
  assert lhs==rhs
print('PASS: E_ij+E_kj=3+A as formal linear combination of (edge),(in) for all 12 (r,j), no fixed t.')
e=Q(5,8)
assert 2+e==Q(21,8)
assert (10+e/2)*(3-e)==Q(3135,128)>24
assert 6*(2+e)<17
assert Q(23,48)+Q(15,28)>(1+e)/2
gap=lambda z:27*(Q(73,48)*z-Q(15,2))-(Q(21,16)*z+Q(15,2))*z
assert (gap(10),gap(14))==(Q(15,8),Q(81,8))
s1=(12-Q(25,3))/(1-e/2)
assert s1==Q(16,3) and 1+s1/2==Q(11,3)<Q(24,5)
assert 27*(11+e+2)/(2*(11+e+27))==Q(981,206)<Q(24,5)
assert Q(24,5)*e==3
assert (6-e)/27>Q(3,16)
lp=(2+Q(3,16)-e/2)*(10+e/2)-16
assert lp==Q(427,128) and lp*Q(3,16)-e==Q(1,2048)
for lo,eps in ((Q('9.47'),Q('0.07')),(Q('9.81'),Q(1,8))):
 dr=lo*(1-eps/2)
 assert dr>8 and (12-dr)/(1-eps/2)<3<lo/3
 assert 1-eps/2-Q(15,2)/lo>Q(1,6)
 assert Q(15,2)/lo+4*eps/3<1
 assert Q('10.71')*(1+3*eps/2)/(1+eps/2)<12
assert (Q('10.71')+Q(15,2))/(2-Q(3,16)-Q(15,2)/Q('9.47'))<18
assert Q(91,96)*Q(47,5)*Q(5,3)-Q(11,12)*Q(81,5)==Q(1,1440)
assert (9-Q(13,4))/3==Q(23,12)>Q(7,4)
assert 4*Q(9,4)==9
z=4+72/(12-e)
d=z*(1+e/2)
assert z==Q(940,91) and d==Q(705,52)
assert 7*z*z-(d+64)*z+4*d==0 and 2/z==Q(21,8)/d
y=Q(42525,2453)
assert Q(21,8)/y==808/(191*y+2025)
print('PASS: ranges (i), (ii), strict constants, threshold d_m and affine comparison.')
getcontext().prec=60
src=(Path(__file__).resolve().parents[2]/'unrestricted/shorter-q/endpoint.tex').read_text()
ds={'$h$':(D(161)+D(65521).sqrt())/44,'$d_a$':D(2355)/232,'$d_b$':(D(103706**2+4*59401*7884675).sqrt()-103706)/(2*59401),'$d_g$':D(759)/65,'$d_\\star$':(8531-2*D(916369).sqrt())/520}
for x in src.splitlines()[200:212]:
 c=[v.strip() for v in x.replace('\\\\','').split('&')]
 if not c[0]:d=D(c[1])
 else:d=ds[c[0]]
 if d<=ds['$h$']:z=d
 elif d<=ds['$d_a$']:
  a=D(688);b=172*(5*d-18)-4*(106*d+135);k=-(106*d+135)*(5*d-18)-1944*(d+D('7.5'))
  z=(-b+(b*b-4*a*k).sqrt())/(2*a)
 elif d<=ds['$d_b$']:z=(191*d+2025)/404
 else:z=(d+64+(d*d+16*d+4096).sqrt())/14
 assert [D(x) for x in c[1:]]==[round(v,6)for v in [d,3/(150-4*d),z,2/z]]
assert abs((2*d/z-2)-(2949-3*D(916369).sqrt())/160)<D('1e-55')
assert abs(z-(1175+D(916369).sqrt())/208)<D('1e-55')
labels=Counter(re.findall(r"\\label\{([^}]*)\}",src))
refs=Counter(re.findall(r"\\(?:eq)?ref\{([^}]*)\}",src))
assert max(labels.values())==1 and not (refs.keys()-labels.keys())
print('PASS: §1 all 12 rounding rows, §9 z_star and epsilon_star at 60 decimal digits. Labels and references match.')
