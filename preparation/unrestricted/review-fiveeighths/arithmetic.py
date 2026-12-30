"""Recheck the scalars and the alternative proof, with rational arithmetic."""
from fractions import Fraction as Q
import platform,os
assert __debug__
print(platform.platform(),platform.machine(),platform.python_version(),(os.nice(0) if hasattr(os,'nice') else 'n/a'))
e=Q(5,8)
# Original extension.
assert 24/Q(10)+2+Q(3,5)==5 and 24/Q(51,5)+2+e<5
assert (Q(51,5)-4)*(12-Q(3,5))<72
assert 6*(2+e)<17
assert (1+2*e)==Q(9,4)
assert Q(5,2)*(1+2*e)<8 and 18-4*(1+2*e)>7
assert 4*e<3
assert 1+2*e-Q(7,4)==Q(1,2)
assert (9-(2+2*e))/3==Q(23,12)>Q(7,4)
assert Q(9,4)<3 and 1+Q(7,4)<3
assert 1-e/2-e/(1+e)>Q(3,10) and 1-e>Q(3,10)
assert 1+(12-10*(1-e/2))/(1-e/2)/2<Q(19,4)
for w in (Q(0),Q(3,4)):
 assert (9+e+Q(15,2)*(1-w))/(Q(13,10)-w)<=Q(230,11)<21
assert Q(19,4)*e<3
theta=Q(1,5)
gaps=[]
for D in (Q(10),Q(192,11)):
 for T in (Q(0),e):
  den=2-T/2-(e-theta+Q(15,2)/D)/(1+T)
  bound=Q(21,16)*D+Q(15,2)
  assert (6-e)/(1+T)-bound<0
  gaps.append((6-e)*den-theta*bound)
assert min(gaps)==Q(4181,56320)>0
assert theta*((2-e/2+theta)*Q(51,5)-16)==Q(1301,2000)>e
assert theta*((2-Q(3,5)/2+theta)*10-16)==Q(3,5)
print('Original extension, minimum theta gap',min(gaps))
# Alternative proof D>10+e/2, L Lemma 3.1.
assert (10+e/2)*(3-e)==Q(3135,128)>24
C=Q(23,48)+Q(15,28)
assert C>(1+e)/2
def gap27(d):
 return 27*(Q(73,48)*d-Q(15,2))-(Q(21,16)*d+Q(15,2))*d
assert gap27(10)==Q(15,8)>0 and gap27(14)==Q(81,8)>0
print('b<27 concave check',gap27(10),gap27(14))
s1=(12-Q(50,6))/(1-e/2)
assert s1==Q(16,3)
p1=11+e
f2=27*(p1+2)/(2*(p1+27))
assert f2==Q(981,206)<Q(24,5)
assert 1+s1/2==Q(11,3)<Q(24,5)
print('Amplification:',1+s1/2,f2,'max cost',f2*e)
assert e*(1+12/Q(2))<6
assert (6-e)/27>Q(3,16)
p1lo=(2+Q(3,16)-e/2)*(10+e/2)-16
assert p1lo==Q(427,128) and p1lo*Q(3,16)-e==Q(1,2048)
print('absence from Y impossible, margin',p1lo*Q(3,16)-e)
z=4+72/(12-e)
d=z*(1+e/2)
assert z==Q(940,91) and d==Q(705,52)
assert 7*z*z-(d+64)*z+4*d==0 and 2/z==Q(21,8)/d
y=Q(42525,2453)
assert Q(21,8)/y==808/(191*y+2025)
print('D,d,strict affine threshold',z,d,y)
print('PASS')
