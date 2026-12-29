"""Independent exact A1 audit. Reprice each weighted endpoint and rebuild the potential."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import json
if not __debug__: raise RuntimeError
raw=(Path(__file__).resolve().parents[1]/'lower/a1.json').read_bytes()
assert sha256(raw).hexdigest()=='14f3ba8a5cd95fd022b565f0b465c3873ba9878f1e03534680feaff19daaeb32'
d=json.loads(raw)
M=92;J=range(0,M,2);D=range(M)
assert (d['M'],d['J'],d['K'],d['L'],d['unit'])==(M,list(J),5,16,10**8)
s=[Q(1)]
for x in d['inverse_ratios']:
    assert type(x)==int and 0<x<10**8
    s.append(s[-1]*Q(10**8,x))
assert len(s)==93 and 68602530<s[-1]<68602531
B=10**35
def logpiece(x):
    assert 1<=x<=2
    z=1-1/x
    a,b=z.as_integer_ratio()
    p=B;v=0
    for i in range(1,129):
        p=p*a//b
        v+=p//i
    assert 2*B<2**128
    return v,v+385
l2,h2=logpiece(Q(2))
def logs(x):
    k=0
    while x>2:x/=2;k+=1
    l,h=logpiece(x)
    return l+k*l2,h+k*h2
active={t:[j for j in J if j<=t<j+16] for t in range(-1,M)}
assert max(map(len,active.values()))==8
f=Counter();c=Counter();beta=Counter();gamma=Counter();C=Counter()
G=T=0
assert len(d['weights'])==1954
for tag,*indices,v in d['weights']:
    assert all(type(x)==int for x in [*indices,v]) and v>0
    t=indices[-1]
    assert t in D
    if len(indices)>1:
        j=indices[0];assert j in active[t]
    if tag=='cost':
        assert len(indices)==1
        for p in range(t+1):f[p]+=v
        T+=v*logs(s[t+1])[1]
        G-=v*logs(s[t+1])[1]
    elif tag=='costH':
        assert len(indices)==2
        for p in range(j):f[p]+=v
        for p in range(j,t+1):c[j,p]+=v
        T+=v*logs(2*s[t+1]-s[j])[1]
        G+=v*(B*(1-s[j]/s[t+1])-logs(s[j])[1]-2*logs(s[t+1]/s[j])[1])
    elif tag=='evt':
        assert len(indices)==1
        beta[t]+=v;G+=v*logs(s[t+1]/s[t])[0]
    elif tag=='evtH':
        assert len(indices)==2
        gamma[j,t]+=v;G+=2*v*(logs(s[t+1]/s[t])[0]-B*(s[j]/s[t]-s[j]/s[t+1]))
    else:
        assert tag=='occ'
        j,u,t=indices;assert j<=u<=t
        G+=v*B*(1-s[u]/s[t+1])*(1+(s[u]-s[j])/s[t+1])
        for p in range(j-1,u):
            for q in range(u,t+1):C[j,p,q]+=v
tail={};checks=0
for j in J:
    for t in range(j,min(M,j+16)):
        for p in range(j-1,t+1):C[j,p,t]-=c[j,t]
    for p in reversed(range(j,min(M,j+16))):
        tail[j,p]=0
        for t in reversed(range(p,min(M,j+16))):
            a=C[j,p,t]+gamma[j,t]+tail[j,t]
            if t==p: assert a<=tail[j,p]
            else:tail[j,p]=max(a,tail[j,p])
            checks+=1
V={};moves=0
for p in reversed(range(-1,M)):
    for seq in combinations_with_replacement((5,4,3,2,1),len(active[p])):
        seen=dict(zip(active[p],seq));v=0
        for t in range(max(p,0),M):
            r=2*(beta[t]-f[t]);diff=-beta[t];match=[];flip=[]
            for j in active[t]:
                k=seen.get(j,0)
                match.append(min(k+1,5));flip.append(5 if k else 1)
                if k==0:r+=2*C[j,j-1,t]
                elif k<5:
                    r+=2**k*(C[j,p,t]+(tail[j,t] if k==4 else 0))
                    diff+=2**k*gamma[j,t]
            x=t,tuple(match);y=t,tuple(flip)
            for reward in (r,r+diff):
                moves+=1
                loops=(x==(p,seq))+(y==(p,seq))
                rhs=reward+(V[x] if x!=(p,seq) else 0)+(V[y] if y!=(p,seq) else 0)
                if loops==2:assert rhs<=0
                else:v=max(v,-((-rhs)//(2-loops)))
        V[p,seq]=v
print('states moves checks initial',len(V),moves,checks,V[-1,()])
assert (len(V),moves,checks,V[-1,()])==(40193,3309248,5612,431529)
G=G/B-V[-1,()];T=Q(T,B)
target=Q('.1607242531844289')
for label,x in [('G lower',G),('T upper',T),('margin lower',G-target*T),('ratio lower',G/T)]:
    a,b=divmod(x*10**24,1)
    if label=='T upper':a+=1
    print(label,'%d.%024d'%divmod(a,10**24))
assert T>0 and G-target*T>Q('.002393452535')
weight=sum(row[-1] for row in d['weights'])
assert 2*s[-1]<2**28
eps=Q(weight*28*385,B)
assert G+3*eps-Q('.1607242531844290')*(T-eps)<Q('-.00720')
assert (G+3*eps)/(T-eps)<Q('.160724253184428924938965')
print('weight total',weight,'PASS next decimal excluded for this ratio')
