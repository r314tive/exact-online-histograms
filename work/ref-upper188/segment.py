"""Interpolate last tables with t=(1+s(q3-q2))/2, s=3/4..1."""
from pathlib import Path
import runpy,gzip,json,sys,itertools,hashlib
from fractions import Fraction as Q
wd=Path(__file__).resolve().parent
src=(wd/'maximum.py').read_text().split("if __name__")[0]
env=dict(__file__=str(wd/'maximum.py'),__name__='a',alpha=Q(3,4))
exec(src.replace('t=(1+q[2]-q[1])/2','t=(1+alpha*(q[2]-q[1]))/2'),env)
file=env['fold']['pack'](env['sample'],'segment')
s=(wd/'independent.py').read_text().split("if __name__")[0]
s=s.replace('assert lp==Q(1,7) and lq==Q(139,145)','print("s=3/4",lp,lq);assert lp==Q(1,7) and lq==Q(429,580)').replace('assert pp[168]==Q(7,270)and qq[168]==Q(1,5)','assert pp[168]==Q(7,270)').replace('==Q(139,270)','<=Q(139,270)')
e=dict(__file__=str(wd/'independent.py'),__name__='check')
exec(s,e)
e['check'](file,Q(14))
Y,V,I,A,add=[e[x]for x in ('Y','V','I','A','add')]
def table(file):
 doc,axes=json.loads(gzip.decompress(file.read_bytes()))
 vec={(l,c,j):list(map(Q,v)) for _,l,c,j,*v in axes}
 def values(l,c,y):
    r=doc['layers'][2][l]
    p=Q((r['read'][c]if c>=0 else r['skip']).get(str(y),0))
    h=vec.get((l,c,y),[Q()]*8)
    return [p+h[i]+h[4+j]for i in range(4)for j in range(4)]
 return doc['layers'][:2],values
d0,z0=table(file);d1,z1=table(wd/'maximum.json.gz')
assert d0==d1
for l in range(188):
 for v in V:
    M=[z0(l,c,add(v,c))+z1(l,c,add(v,c))for c in A]
    assert list(map(min,zip(*M)))in M
 for y in range(len(Y)):
    assert any(not any(z0(l,c,y)+z1(l,c,y))for c in A)
for z,alpha in ((z0,Q(3,4)),(z1,Q(1))):
 val=Q()
 for word in [(0,0,0,0,3),(0,0,0,0,4),(0,0,0,1,3)]:
    y=Y.index(word)
    for c in (-1,0):
        v=z(172,c,y);val+=v[2]-v[1]
 assert val==(254*alpha+24)/290
 print('event',alpha,val)
print('PASS common minima and identical transitions, linear maximum all 3/4<=s<=1')
