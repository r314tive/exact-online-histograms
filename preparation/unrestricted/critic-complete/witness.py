"""Six observed events covering all 22 labels, using the same vertices and
histograms across all interpolated families, including both beyond-t cases.
This is an optional symbolic refinement of audit.py.
"""
from pathlib import Path
from fractions import Fraction as F
import runpy, os, sys
from hashlib import sha256
wd=Path(__file__).resolve().parent
root=wd.parent
audit=runpy.run_path(str(wd/'audit.py'))
P,X,ZERO,ONE,divp,idx,log,empty=[audit[k] for k in (
    'P','X','ZERO','ONE','divp','idx','log','empty')]
assert __debug__
for p in (Path(__file__),wd/'audit.py'):log('File SHA256',p.name,sha256(p.read_bytes()).hexdigest())
# Each formula below is (constant, coefficient of epsilon). The weight is
# m_i for 166..185, D for the last two. Vertices 5..8 denote q_1..q_4.
witnesses=[
 (0,1,3,'00024',{166:(-F(1,24),-F(1,36)),176:(F(1,24),F(1,36)),179:(-F(1,45),-F(2,135)),
                  180:(-1,-F(2,3)),186:(-1,0),187:(1,0)}),
 (0,2,4,'00013',{171:(F(1,24),-F(1,36)),174:(-F(1,45),F(2,135)),175:(-1,F(2,3)),
                  181:(-F(1,24),F(1,36)),184:(F(1,45),-F(2,135)),185:(1,-F(2,3))}),
 (2,1,3,'00234',{169:(F(2,45),-F(1,135)),170:(2,-F(1,3))}),
 (0,6,7,'00002',{167:(F(3,4),0),168:(-F(3,4),0)}),
 (0,6,7,'00001',{172:(-F(3,4),0),173:(F(1,60),0),177:(F(3,4),0),178:(-F(1,60),0)}),
 (0,6,8,'00001',{182:(F(3,4),0),183:(-F(1,60),0)})]
assert sorted(i for *_,g in witnesses for i in g)==list(range(166,188))
def hist(s):return idx[tuple(map(int,s))]
def delta(law,c,a,b,h):
    return sum(v[a]-v[b] for (z,y),v in law.items() if z in (-1,c) and y==hist(h))
for name,(folder,stem,n,l,r) in audit['FAMILIES'].items():
    inputs=[root/folder/f'{stem}-{i}.json.gz'for i in range(n+1)] if n else [root/folder/f'{stem}.json.gz']
    laws=[audit['read_machine'](audit['load'](p))[2] for p in inputs]
    _,nodes,sig,newton,A,N,G,Z,mix,M,E,*_=audit['check_parameters'](name)
    sig.pos(A-4*(N-A))
    for c,a,b,h,group in witnesses:
        for i,(u,v) in group.items():
            W=M[i] if i<=185 else A
            obs=newton(tuple(delta(row[i],c,a,b,h)*E[i](x) for x,row in zip(nodes,laws,strict=True)))
            expected=u*A+v*2*(N-A)
            assert obs*W*A==expected*G*E[i],(name,i)
            sig.pos(expected if u>0 else -expected)
            if i==170:assert obs*A==2*G*E[i]
            if i==177:assert obs*(150*G-4*N)==3*G*E[i]
    log('PASS six event choices, 22 strict witnesses, sharp p and q witnesses',name)
# Check their continuation to the earlier cap from the actual slopes.
# transferral preserves weighted differences, as independently checked
# in transfer.py. The factor of 186 on that arc needs a rescaling.
def parse(s):
    l,t,r=s.partition('~')
    return P([F(l),F(r if t else 0)])
H=(161+X)/44
K=X*X-65521
rows=[{}for _ in range(188)]
for flag,i,c,h,*v in audit['load'](root/'read-wide8/cap-axes.json'):
    rows[i][c,h]=(ZERO,*map(parse,v))
for c,a,b,h,group in witnesses:
    for i,(u,v) in group.items():
        factor=H if i in (170,175,180,185,186,187) else F(75,2)-H if i in (167,168,172,177,182) else ONE
        actual=delta(rows[i],c,a,b,h)
        assert not divp(actual*factor-u,K)[1],(i,actual,factor,u)
log('PASS h transfer anchor, same 22 witnesses at epsilon=0')
