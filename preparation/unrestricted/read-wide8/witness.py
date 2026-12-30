"""Measure the quantities attaining both bounds on the raw endpoint."""
import os,runpy,sys
from itertools import combinations_with_replacement
from pathlib import Path
assert __debug__
env=runpy.run_path(str(Path(__file__).resolve().with_name('check.py')))
num,D=env['number'],env['H']
doc,axes=env['get']()
Y=list(combinations_with_replacement(range(5),5))
def y(*v):return str(Y.index(tuple(sorted(v))))
s=y(0,0,2,3,4)
v3=y(0,0,1,2,4)
v4=y(0,0,1,2,3)
_,T,L=doc['layers']
def load(row,field,key):return num(row[field].get(key,0))
def mass(row,l,scale):return num(scale)*num(row.get(str(l),0))
def values(row,c,key):
    return [num(L[row]['read'][c].get(key,0))+sum(num(v[p]) for t,l,i,h,*v in axes if l==row and c==i and str(h)==key) for p in (2,3)]
def user(row):return [mass(row,l,69)for l in (187,186)]
def row(s,c=0):return T[s]['next_read'][c]if c>=0 else T[s]['next_skip']
def pair(s,c=0,m=69):
    a,b=(mass(row(s,c),l,m)for l in (187,186))
    return (a-b)/D,b/D
x=D*load(L[187],'skip',s)
y0=D*load(L[186],'skip',s)
assert x==12-D
assert y0==(33*D-180)/(2*D+15)
for l,w,sign in [(187,x,1),(186,y0,-1)]:
    z3,z4=values(l,1,v3),values(l,1,v4)
    assert z3[1]-z3[0]==2*sign/D and z4[0]-z4[1]==2*sign/D
    assert z3[0]+z4[0]+w/D==1
    print(l,'scaled skip',w,'V13',z3,'V14',z4)
w=1-num('15/2')/D
C=2*D-x-y0
assert (1+3*w/8)*C==num('27/2') and (2-w)*(x+y0)==21-D
assert pair(45,-1)[0]==1
assert pair(46,0,num('45/2'))==(1,0)
assert pair(153,0,num('15/2'))==(w,0)
assert pair(45)==(w-2,2-w)
assert pair(44,0,num('123/2'))==(0,0)
assert pair(44,2,num('123/2'))==(0,0)
assert pair(33,2,num('123/2'))[0]==0 and pair(33,2,num('123/2'))[1]>0
print('PASS pair coefficients, active capacities and tight (12), (13), (14), (15)')
