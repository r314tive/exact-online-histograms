"""Direct verification of the 5 <= d <= h transfer cited in section 11.
Uses audit.py for basic rational polynomial arithmetic and prefix targets.
All label masses and weighted laws interpolate affinely between the endpoints.
"""
import runpy
from pathlib import Path
from hashlib import sha256
from functools import cache
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations
import os,sys
wd=Path(__file__).resolve().parent
a=runpy.run_path(str(wd/'audit.py'))
P,X,ZERO,ONE,divp,endpoint,log,empty,evalv,addv,diffv=[a[k] for k in (
    'P','X','ZERO','ONE','divp','endpoint','log','empty','evalv','addv','diffv')]
alph,idx,windows,old,plus_old,corners=[a[k] for k in ('alph','idx','windows','old','plus_old','corners')]
assert __debug__
log('Checker hash',sha256(Path(__file__).read_bytes()).hexdigest())
log('Shared prefix targets and polynomial operations',sha256((wd/'audit.py').read_bytes()).hexdigest())
K=X*X-65521
sign=endpoint(K)
H=(161+X)/44
@cache
def reduceq(p):return divp(p,K)[1]
@cache
def inverse(p):
    u,v=(tuple(reduceq(p))+(F(),F()))[:2]
    inv=P([u,-v])/(u*u-65521*v*v)
    assert reduceq(p*inv)==ONE
    return inv
def num(s):
    left,token,right=s.partition('~')
    return P([F(left),F(right if token else 0)])
def pos(p):assert sign(p)>0,p
def nn(p):assert sign(p)>=0,p
def mult(v,w):return tuple(reduceq(x*w) if x else ZERO for x in v)
assert not reduceq(22*H*H-161*H-450) and sign(H-5)==1
base=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else wd.parent
doc=a['load'](base/'read-wide8/cap.json')
axes=a['load'](base/'read-wide8/cap-axes.json')
first,middle,last=doc['layers']
assert doc['k']==5 and [len(first),len(middle),len(last)]==[126,179,188]
assert a['canonical_hash'](first)==a['LAYER0_HASH']
assert first==a['load'](base.parent/'exact/data/machine179.json')['layers'][0]
mid=[(r['read'],r['skip'])for r in middle]
A=range(188)
S={170,175,180,185}
Q={167,168,172,177,182}
changed=S|Q|{186}
def mass(i,d):
    if i in S:return d
    if i in Q:return F(75,2)-d
    if i==186:return d+F(15,2)
    return ONE
D=(H,P(5))
E=[[mass(i,d) for i in A] for d in D]
for m in E:
    for x in m:pos(x)
def entries(row,prefix):
    assert len(row[prefix+'read'])==5
    for b,col in enumerate([row[prefix+'skip'],*row[prefix+'read']],-1):
        for j,s in col.items():
            n=int(j)
            assert str(n)==j and 0<=n<(188 if prefix else 126)
            x=num(s)
            pos(x)
            nn(1-x)
            if not prefix:assert b==-1 or b in windows[n]
            yield (b,n),x
T=[{} for _ in A]
for u,row in enumerate(middle):
    for (b,i),x in entries(row,'next_'):T[i][u,b]=x
C=[{k:(p,*empty[1:]) for k,p in entries(row,'')} for row in last]
seen=set()
for flag,i,b,j,*rhs in axes:
    assert flag==1 and 166<=i<=187 and (i,b,j)not in seen and len(rhs)==8
    seen.add((i,b,j))
    v=tuple(map(num,rhs))
    assert any(v) and not sum(v[:4],ZERO) and not sum(v[4:],ZERO)
    C[i][b,j]=(C[i][b,j][0],*v)
R=[{key:mult(v,E[0][i]) for key,v in row.items()} for i,row in enumerate(C)]
T5=[s.copy()for s in T]
R5=[s.copy()for s in R]
gap=H-5
def change(row,key,p):
    x=reduceq(row.get(key,ZERO)+p)
    nn(x)
    if x:row[key]=x
    else:row.pop(key,None)
def transfer(i,l,key,amount):
    nn(amount)
    if not amount:return
    donor=R5[i][key]
    assert not any(donor[1:])
    for dest,sgn in ((i,-1),(l,1)):
        v=R5[dest].get(key,empty)
        w=(v[0]+sgn*amount,*v[1:])
        if any(w):R5[dest][key]=w
        else:R5[dest].pop(key,None)
for i,k in enumerate((44,33,26,20),1):
    label=165+5*i
    q=label-3
    U=tuple(c for c in alph if c!=i)
    s=idx[(0,*U)]
    unit=(139,137,135,134)[i-1]
    assert C[s]=={(-1,s):(ONE,*empty[1:])}
    assert C[unit]=={(c,idx[tuple(sorted((*U,c)))]):(ONE,*empty[1:])for c in alph}
    assert set(T[label])=={(k,0)}|{(k+1,h) for h in range(1,5) if h!=i}
    assert T[q]=={(k,0):E[0][q]*F(2,123)}
    skip=R[label][-1,s][0]
    if i==1:assert skip==H-3
    ds=gap if i==1 else skip
    du=gap-ds
    nn(ds);nn(du)
    transfer(label,q,(-1,s),ds)
    for c in alph:transfer(label,q,(c,idx[tuple(sorted((*U,c)))]),du)
    for branch,x in T[label].items():
        scale=F(123,2) if branch==(k,0) else F(69)
        assert x*scale==H
        change(T5[label],branch,-gap/scale)
        if branch==(k,0):change(T5[q],branch,gap/scale)
        else:
            change(T5[s],branch,ds/scale)
            change(T5[unit],branch,du/scale)
    log('PASS donor, q recipient, unit recipients, weighted skip and preparation removed at d=5',label,q,s,unit,ds,du)
assert T[168]=={(45,0):E[0][168]/69} and T[186][45,0]*69==E[0][186]
transfer(186,168,(-1,29),gap)
for branch,x in T[186].items():
    drop=reduceq(x*gap*inverse(E[0][186]))
    change(T5[186],branch,-drop)
    change(T5[168 if branch==(45,0) else 29],branch,drop)
log('PASS 186 donor transfer on branches',len(T[186]))
RT,TT=(R,R5),(T,T5)
for i in A:
    if i in changed:
        assert set(T[i])==set(T5[i])
        assert all(not reduceq(v*E[1][i]-T5[i][b]*E[0][i]) for b,v in T[i].items())
    else:assert E[0][i]==E[1][i]==ONE and R[i]==R5[i]
    for k in set(R[i])|set(R5[i]):
        assert R[i].get(k,empty)[1:]==R5[i].get(k,empty)[1:]
log('PASS slopes of all weighted laws are constant, varying laws have constant column/mass ratios')
def admissible(v):return all(sign(evalv(v,p,q))>=0 for p,q in corners)
for e in range(2):
    for i in A:
        assert TT[e][i]
        for x in TT[e][i].values():pos(x)
        row=RT[e][i]
        sums=[empty]*6
        for (c,j),v in row.items():
            assert admissible(v)
            sums[c]=addv(sums[c],v)
        assert all(addv(sums[c],sums[-1])==(E[e][i],*empty[1:]) for c in alph)
for i in A:
    totals=[empty,empty]
    for js in plus_old:
        rows=[ [RT[e][i].get((c,j),empty) for c,j in enumerate(js)] for e in range(2)]
        for best in alph:
            if all(admissible(diffv(other,row[best])) for row in rows for other in row):
                for e in range(2):totals[e]=addv(totals[e],rows[e][best])
                break
        else:raise AssertionError(('common prep minimum',i,js))
    for e in range(2):RT[e][i][-2,-1]=totals[e]
log('PASS normalized and nonnegative laws, 13160 common minima at 16 corners and both endpoints')
def branch_summary(e):
    totals=defaultdict(lambda:defaultdict(lambda:empty))
    trans=[defaultdict(dict) for _ in mid]
    for i in A:
        inv=inverse(E[e][i])
        for (u,c),x in TT[e][i].items():
            trans[u][c][i]=x
            ratio=reduceq(x*inv)
            branch=totals[u,c]
            for key,v in RT[e][i].items():
                branch[key]=addv(branch[key],mult(v,ratio))
    for i,(r,s)in enumerate(mid):
        out=a['sparse']({'read':r,'skip':s},126,'')
        mass=a['check_row'](out)
        for c in a['branches']:assert sum(trans[i][c].values(),ZERO)==P(mass[c])
    return trans,{b:{k:v for k,v in row.items() if any(v)} for b,row in totals.items()}
trans,summary=branch_summary(0)
assert summary==branch_summary(1)[1]
log('PASS equal aggregate raw laws and true preparation at every branch, total',len(summary))
a['prefix_checks'](first,mid,trans,ONE,ONE,[({b:ONE},v)for b,v in summary.items()],field=True)
p_labels=set()
q_labels=set()
for i,row in enumerate(R):
    q=i in Q|{173,178,183}
    axis=range(5,9) if q else range(1,5)
    forbidden=range(1,5) if q else range(5,9)
    assert all(not any(v[t] for t in forbidden) for v in row.values())
    if i<166:
        assert all(not any(v[1:]) for v in row.values())
        continue
    best=ZERO
    for c in alph:
        out=defaultdict(lambda:empty)
        for (b,j),v in row.items():
            if b in (-1,c):out[j]=addv(out[j],v)
        for u,w in combinations(axis,2):
            size=sum(((x[u]-x[w])*sign(x[u]-x[w]) for x in out.values()),ZERO)/2
            if sign(size-best)>0:best=size
    pos(best)
    if q:q_labels.add(i)
    else:p_labels.add(i)
    if i in S:assert best==P(2)
    elif i in Q:assert best==P(F(3,4))
    elif i in (186,187):assert not reduceq(best*H-2*E[0][i])
    elif q:nn(P(F(3,130))-best)
    else:nn(P(F(1,12))-best)
    for e,d in enumerate(D):
        if q:nn(3*E[e][i]-best*(150-4*d))
        else:nn(2*E[e][i]-best*d)
assert len(p_labels)==14 and len(q_labels)==8 and p_labels.isdisjoint(q_labels)
log('PASS transfers for 5 <= d <= h. Width 188, slice price 14, product 22, Lp=L=2/d, Lq=3/(150-4d)')
