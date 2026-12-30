"""Ordered quadratic comparisons for the end of 2/d and its continuation."""
from pathlib import Path
import runpy, os
assert __debug__
ctx=runpy.run_path(str(Path(__file__).with_name('quadratic.py')))
Q,D=ctx['Q'],ctx['Dstar']
V=Q(15,2)
w0=1-V/D
w1=13/D-1
w2=V/D
def f(w):
 return (Q(8,3)+w)*(2*D-(21-D)/(2-w))+Q(8,3)*max(0,D*(1+w)-13)
assert Q(2,15)<w0<w1<w2<1 and w0<Q(21,100)
assert f(w0)==36 and f(w1)>36 and f(w2)>36
for w in (w0,w1,w2):
 print('w',w,'f-36',f(w)-36,'approximately',float(w),float(f(w)-36))
h=lambda w:(128-15*w)/((Q(8,3)+w)*(5-2*w))
d=lambda w:(2-w)*h(w)-V
assert h(w0)==d(w0)==D
assert h(Q(2,15))==Q(675,71) and d(Q(2,15))==Q(1455,142)
assert 2/h(Q(2,15))==Q(142,675) and 3/(150-4*d(Q(2,15)))==Q(71,2580)
assert -472+1536*Q(21,100)<0
assert Q(9)<h(Q(21,100))<h(Q(2,15))<10
assert ctx['Sstar']==12/D-1 and ctx['Tstar']==(D-3+w0*(12-D))/((2-w0)*D)
print('d*',D,float(D),'Lp',2/D,float(2/D),'Lq',3/(150-4*D),float(3/(150-4*D)))
print('PASS exact comparisons, endpoints, pure skip ratios and derivative bound')
