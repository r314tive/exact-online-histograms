"""Conservative interval bounds at the worst allowed denominator."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
D=3
u=Q(1,100*D*D)
a=Q(11,2); b=Q(551,100)
assert 1+(9+2*u)/(2-u)<b and 1-(9-2*u)/5 < -Q(3,4)
assert a**2-6*a+3>0 and b*b-8*a+1<0
assert a*a-5*a+1>0 and 4*(b-1)*(b*b-5*b+1)<69
assert 6*a*a-16*a+6>99 and 69-Q(3,4)*99<0
print("cubic ratio upper",1+(9+2*u)/(2-u),"L upper",4*(b-1)*(b*b-5*b+1))
D=4
e=Q(1,100*D*D)
A=Q(2); B=Q(2002,1000); C=Q(16,3); V=Q(535,100)
assert 1+(5+3*e)/(5-e)<B and B*(1+(5+3*e)/(3-2*e))<V
lo=C*C-4*B*V+2*C+A*A
hi=V*V-4*A*C+2*V+B*B
pmax=2*B*V-2*A*A-4*C+2*B
assert Q(1,4)<lo<hi<Q(2,3) and pmax<-Q(39,10) and hi+Q(2,5)*pmax<0
gap=(2+e)**2*5*(10+2*e)/4
midneg=Q(5,2)**2*(Q(15,2)-e)*(Q(11,2)-2*e)
midpos=Q(3,2)*(Q(7,2)-e)*(Q(3,2)-2*e)*Q(13,2)
assert gap<51<min(midpos,midneg)
print("quartic endpoint range",lo,hi,"parenthesis upper",pmax)
print("quartic M upper",gap,"fixed gap lower",midneg,midpos)
e=Q(1,2500)
M=26*Q(601,100)**2*Q(1201,100)**2/16
X4=4*(9-e)*(10-2*e)*(16-3*e)*(21-4*e)
X23=23*10*9*3*(2-4*e)
Y4=4*(23-e)*(22-2*e)*(16-3*e)*(11-4*e)
Y17=17*(10-e)*(9-2*e)*(3-3*e)*2
assert M<8500<min(X4,X23,Y4,Y17)
print("triangular quintic M upper",M,"fixed gap lower",min(X4,X23,Y4,Y17))
D=5
X=Q(1,100*D)
M=5*(2+e)**2/(4*(1-5*X))
J=Q(3,2)*(Q(7,2)-X)*(Q(3,2)-X)
assert M<6 and J>7
print("high degree M upper",M,"left sample lower",J)
