"""Reproduce the two altered 188/189 examples in the 1/2 blend (A).
The only search output needed is solution-A.json.gz."""
from pathlib import Path
from fractions import Fraction as F
import ast, gzip, hashlib, json, os, sys
from collections import Counter
import runpy
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
wd0=Path(__file__).resolve().parent
u0=wd0.parent
source0=u0/'ref-upper-degree/replay.py'
assert hashlib.sha256(source0.read_bytes()).hexdigest()=='ce0e8c15e1868d43b0bc71e76ec004a9c5eaf63034f0f21383c0c17c0550aa76'
state={'__file__':str(source0)}
exec(compile(source0.read_text().split('for h in (F(29,4),F(0)):')[0],str(source0),'exec'),state)
globals().update({k:v for k,v in state.items() if not k.startswith('__')})
solraw=(wd0/'solution-A.json.gz').read_bytes()
assert hashlib.sha256(solraw).hexdigest()=='01f8129694c129810d15c6b4924c18f778a32814550cc6318b7d410b58a6b223'
sol=json.loads(gzip.decompress(solraw))
U=[('01234'.replace(str(i),'')) for i in A]
def res(v):
 P=prep(v)
 return Counter({(c,y.replace(str(c),'',1)):t-P[y.replace(str(c),'',1)]for (c,y),t in v.items()if c>=0 and t>P[y.replace(str(c),'',1)]})
def weight(l):
 i,k=divmod(l-166,5)
 return [24,F(53,3)if not i else 27,45,45,F(35,3)if not i else F(21,2)][k]
def czero(j,c):
 if j!=c:return {j:F(1)}
 if j==1:return {2:F(1)}
 if j==2:return {1:F(1)}
 return {1:F(1,2),2:F(1,2)}
def trans0(h):
 Z=[]
 for n,row0 in enumerate(sec):
    rr={k:v for k,v in row0.items() if k not in ('next_read','next_skip')}
    rr.update({'next_skip':{},'next_read':[{} for _ in A]})
    for c,g in enumerate([row0['next_skip'],*row0['next_read']],-1):
        for l,v in g.items():
            if 162<=int(l)<187:
                (rr['next_skip']if c<0 else rr['next_read'][c])[l]=v
    Z.append(rr)
 for key,v in sol.items():
    s,c,l=key.split('.')
    if s=='F':continue
    z=Z[int(s)]
    assert not 162<=int(l)<187
    (z['next_skip']if c=='-1'else z['next_read'][int(c)])[l]=str(F(v)/56)
 r=Z[33]['next_read'][0]
 assert F(r.pop('172'))==F(18,41)
 for l,v in [(172,265-h),(137,30),(13,5*h),(188,29-4*h)]:
    if v:r[str(l)]=str(F(r.get(str(l),'0'))+F(v,738))
 return Z
def pi(i):return 3-i if i in (1,2)else i
def perm(v):return ''.join(sorted(str(pi(int(i)))for i in v))
def blend(p,q):
 v=base(p,q);old=base(pi(p),pi(q))
 for i in A:
    v[153+i]=Counter({(c,add(U[j],c)):x for c in A for j,x in czero(i,c).items()})
    if i not in (1,2):continue
    z=157+i
    v[z]=Counter({(k,y):F(3,11)for k,y in v[z]if k==-1})
    v[z].update({(c,add(U[j],c)):F(2,33)*(1-czero(i,c).get(j,0)) for c in A for j in A if c!=j})
 for l in range(162,186):
    for (c,y),x in res(v[l]).items():
        if y in U:v[l][c,add(y,c)]-=x
        elif l>=166:v[l][c,add(y,c)]-=x/2
    if l>=166:
        i,k=divmod(l-166,5)
        z=166+(pi(i+1)-1)*5+k
        for (c,y),x in res(old[z]).items():
            if y not in U:v[l][pi(c),add(perm(y),pi(c))]+=x*F(weight(z),2*weight(l))
 for key,vv in sol.items():
    s,l,r=key.split('.')
    if s!='F':continue
    c,y=ast.literal_eval(r)
    v[int(l)][c,add(''.join(map(str,y)),c)]+=F(vv)
 return v
def recoded(p,q,t,f,h,x):
 # Independent x in [-1,1] and u=(q1+q2)*x/2.
 v=machine(p,q,t,f,h)
 b0=base(p,q)
 b1=blend(p,q)
 for l in range(153,186):
    d=diff(b1[l],b0[l])
    v[l].update({k:z*F(324,265-h) if l==172 else z for k,z in d.items()})
 def bump(i,j,k,strength):
    assert i!=j and j!=k and k!=i
    for off in (0,1):
        z=167+5*(i-1)+off
        m=540 if off else [None,212,265-h,324,324][i]
        coeff=F(6*strength*(-1)**off,m)
        v[z][0,add(T(j),0)]+=coeff
        v[z][0,add(T(k),0)]-=coeff
 if q in (1,2):
    bump(2,4,3,x)
    bump(1,3,4,x)
 else:
    bump(2,7-q,1,1)
    bump(1,2,7-q,1)
    bump(q,1,2,1)
 return v
if __name__=='__main__':
 h=F(0)
 for p,q in product(I,I):
    v=recoded(p,q,0,0,h,1)
    for l,row in enumerate(v):
        try:check(row)
        except:print('invalid',p,q,l,min(row.values()),row);raise
    for i in (1,2):
        for off in (0,1):
            z=167+5*(i-1)+off
            m=540 if off else 212 if i==1 else 265-h
            if p==1:print(q,z,[(y,str(m*x)) for (c,y),x in res(v[z]).items() if c==0])
 print('OK')
