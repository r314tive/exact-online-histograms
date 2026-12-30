"""Generate width-187 optimal tables directly from two endpoint certificates.
For the simple family use only flat with delta=0, e.g.
python3 -IBS family.py 17
For 23/3 <= d <= 69/4 an optional second argument in [0,1/3] sets delta.
No solver, imported project code, or network. Results are saved next to this file.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from collections import Counter
import json, os, sys
assert __debug__
wd=Path(__file__).resolve().parent
KNEE,END=Q(23,3),Q(69,4)
Y=[''.join(v)for v in combinations_with_replacement('01234',5)]
def load(name,check):
    raw=(wd/name).read_bytes()
    assert sha256(raw).hexdigest()==check
    return json.loads(raw)
def seed(delta):
    if delta==0:
        return (load('flat.json','caf049ad10e08ae4833f184c3ebf6d57eb304e94d5e08946ee9472bdbb657a0b'),
                load('flat-axes.json','6497ab1c4fd8c03069171afc12a92858cb9cc6ebc9e19f36c58dbd129eeb65f3'))
    assert delta==Q(1,3)
    return (load('../read-one/skip.json','6f10814812be69d095d04d3ed160984f64c8a3b56906238a498015804d9baf26'),
            load('../read-one/skip-axes.json','424e49e0eee179856b3a3bf359cb08a782170f522620a5812eb10aa564c59d0e'))
def vectors(row,prefix=''):
    return [row[prefix+'skip'],*row[prefix+'read']]
def weighted(rows,k):
    return {(c,int(y)):Q(v)*k for c,z in enumerate(vectors(rows),-1) for y,v in z.items()}
def blend(a,b,t):
    return {k:str(x)for k in a.keys()|b.keys() if (x:=(1-t)*Q(a.get(k,0))+t*Q(b.get(k,0)))}
def interpolate(x0,x1,t):
    # x0 is consumed. Every column on which a normalized response changes
    # either stays fixed or is rescaled by a common strictly positive ratio.
    (dat0,axes0),(dat1,axes1)=x0,x1
    f0,T0,L0=dat0['layers']
    f1,T1,L1=dat1['layers']
    assert f0==f1 and 0<=t<=1
    ratios={170:Q(10,11),186:Q(13,12)}
    def axesdict(axis):
        return {(l,c,y):dict(enumerate(xs)) for code,l,c,y,*xs in axis}
    X0,X1=axesdict(axes0),axesdict(axes1)
    changed={l for l in range(187)if L0[l]!=L1[l]}|{z[0]for z in X0.keys()|X1.keys() if X0.get(z)!=X1.get(z)}
    assert set(ratios)<=changed
    for o,w in zip(T0,T1,strict=True):
        assert vectors(o)==vectors(w)
        for a,b in zip(vectors(o,'next_'),vectors(w,'next_'),strict=True):
            for l in changed:
                assert Q(a.get(str(l),0))*ratios.get(l,1)==Q(b.get(str(l),0))
            out=blend(a,b,t)
            a.clear(); a.update(out)
    def parameter(l):
        x=t*ratios.get(l,1)
        return x/(1-t+x)
    for l in changed:
        for a,b in zip(vectors(L0[l]),vectors(L1[l]),strict=True):
            out=blend(a,b,parameter(l))
            a.clear(); a.update(out)
    directions=[]
    for z in sorted(X0.keys()|X1.keys()):
        u=blend(X0.get(z,{}),X1.get(z,{}),parameter(z[0]))
        if u:directions.append([1,*z,*(u.get(i,'0')for i in range(8))])
    return dat0,directions
def params(d,delta):
    assert isinstance(d,Q) and 7<=d<=END and isinstance(delta,Q) and 0<=delta<=Q(1,3)
    assert d>=KNEE or not delta
    if d<KNEE:return d-4,Q(4),Q(5),Q(0)
    return d*(11-3*delta)/23,d*(12+3*delta)/23,15*d/23,(d-KNEE)/(END-KNEE)
def make(d,delta=Q(0)):
    d,delta=Q(d),Q(delta)
    r,n,u,lam=params(d,delta)
    if delta in (0,Q(1,3)):
        data,axes=seed(delta)
    else:
        data,axes=interpolate(seed(Q(0)),seed(Q(1,3)),3*delta)
    _,T,L=data['layers']
    def usage(l):
        return {(s,b) for s,row in enumerate(T)for b,x in enumerate(vectors(row,'next_'),-1) if str(l)in x}
    def pure(i,s,p):
        v='0'+'1234'.replace(str(i),'')
        return {(-1,Y.index('0'+v)):s,**{(c,Y.index(''.join(sorted(v+str(c))))):p for c in range(5)}}
    def shift(l,wt,new,mods):
        assert wt>0 and new>0
        z=Counter(weighted(L[l],wt))
        z.update(mods)
        assert min(z.values())>=0
        for c,tab in enumerate(vectors(L[l]),-1):
            tab.clear()
            tab.update({str(y):str(x/new)for (a,y),x in z.items()if x and a==c})
        for row in axes:
            if row[1]==l:row[4:]=[str(Q(x)*wt/new)for x in row[4:]]
    def move(z,l,m,x,scale):
        assert x>=0
        if not x:return
        z[str(l)]=str(Q(z[str(l)])-x/scale)
        z[str(m)]=str(Q(z.get(str(m),0))+x/scale)
        assert Q(z[str(l)])>0
    n0=Q(9)+Q(9,4)*delta
    r0=END-n0
    sx=(1-lam)*(1+Q(5,4)*delta)
    ux=4*(1-lam)
    assert n0-n==sx+ux
    assert usage(186)=={(44,0),(45,-1)}
    assert Q(T[45]['next_skip']['186'])*69==Q(T[44]['next_read'][0]['186'])*Q(123,2)==n0
    shift(186,n0,n,pure(1,-sx,-ux))
    move(T[45]['next_skip'],186,29,sx,69)
    move(T[45]['next_skip'],186,139,ux,69)
    for i,(k,l,g,h) in enumerate(zip((44,33,26,20),(170,175,180,185),(29,23,21,20),(139,137,135,134)),1):
        cs=set(range(1,5))-{i}
        own=l-3
        assert usage(l)=={(k,0)}|{(k+1,j)for j in cs}
        assert usage(own)=={(k,0)}
        assert weighted(L[g],1)=={key:z for key,z in pure(i,1,0).items()if z}
        assert weighted(L[h],1)=={key:z for key,z in pure(i,0,1).items()if z}
        old=r0 if i==1 else Q(45,4)
        new=r if i==1 else u
        p=(1-lam)*[0,0,(47-18*delta)/8,(41+18*delta)/8][i-1]
        s=old-new-p
        assert s>=0 and p>=0
        shift(l,old,new,pure(i,-s,-p))
        nr=T[k]['next_read'][0]
        assert Q(nr[str(l)])*Q(123,2)==old
        ow=Q(nr[str(own)])*Q(123,2)
        shift(own,ow,ow+s+p+(sx+ux if i==1 else 0),pure(i,s+(sx if i==1 else 0),p+(ux if i==1 else 0)))
        move(nr,l,own,s+p,Q(123,2))
        if i==1:move(nr,186,own,sx+ux,Q(123,2))
        assert Q(nr[str(own)])*Q(123,2)==Q(75,2)-(d if i==1 else u)
        for j in cs:
            rr=T[k+1]['next_read'][j]
            assert Q(rr[str(l)])*69==old
            move(rr,l,g,s,69)
            move(rr,l,h,p,69)
    return data,axes
def store(name,x):
    raw=(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
    file=wd/name
    if not file.exists():
        with file.open('xb')as f:f.write(raw)
    assert file.read_bytes()==raw
    print(name,len(raw),sha256(raw).hexdigest())
if __name__=='__main__':
    assert len(sys.argv)in (2,3),'family.py d [delta]'
    d=Q(sys.argv[1])
    delta=Q(sys.argv[2])if len(sys.argv)>2 else Q(0)
    table,axes=make(d,delta)
    tag='family-'+str(d).replace('/','-')+'-delta-'+str(delta).replace('/','-')
    print('d',d,'delta',delta,'Lp=L',max(Q(11,6)/(d-4),Q(23,6)/d),'Lq',Q(3,4)/(Q(75,2)-d))
    store(tag+'.json',table)
    store(tag+'-axes.json',axes)
