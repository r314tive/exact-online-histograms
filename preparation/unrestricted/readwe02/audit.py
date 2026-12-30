"""Small independent affine check for we02. Only JSON and peel.py as inputs.
Run python3 -IBS audit.py. No LP, library validators, cached vectors or optimization.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy, os, sys, platform, hashlib,json
from math import comb, factorial,prod,lcm
from collections import Counter
from itertools import product, permutations
from functools import cache
if not __debug__:raise SystemExit('enable assertions')
W=Path(__file__).resolve().parent
g=runpy.run_path(str(W/'peel.py'))
for k in ('SRC','DIR','Y','V','A','I','word','select'):globals()[k]=g[k]
U={i:A.replace(i,'')for i in A}
K=dict(zip(I,(44,33,26,20)))
E=lambda i,j:'00'+''.join(x for x in I if x not in (i,j))
SS='*'+A
def read(f):
    b=f.read_bytes();print(hashlib.sha256(b).hexdigest(),f.name)
    return json.loads(b)
base=read(SRC)
# Coordinates are centre + 4 p corrections + 4 q corrections. Each block sums to zero.
Z=(0,)*9
def c(x):return (x,0,0,0,0,0,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def mul(a,x):return tuple(v*x for v in a)
def sub(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def sumv(seq):
    a=Z
    for v in seq:a=add(a,v)
    return a
def lo(v):return v[0]+min(v[1:5])+min(v[5:])
def fixed(v):return not any(v[1:])
def put(d,k,v):
    val=add(d.get(k,Z),v)
    if any(val):d[k]=val
    else:d.pop(k,None)
def mix(label,trans):
    row={}
    for j,w in trans.items():
        for k,r in label[j].items():
            if fixed(w):put(row,k,mul(r,w[0]))
            else:assert fixed(r);put(row,k,mul(w,r[0]))
    return row
def dec(raw):
    # Decode skip, preparation and residual free mass. The centre minimum fixes the candidate.
    sv={};rv={}
    for (a,y),v in raw.items():
        if a=='*':sv[a,y]=v
        else:
            assert a in y
            rv[a,y.replace(a,'',1)]=v
    for t in {t for a,t in rv}:
        z=[rv.get((a,t),Z) for a in A]
        m=min(z,key=lambda v:v[0])
        if m!=Z:sv['-',t]=m
        for a,v in zip(A,z):
            rest=sub(v,m)
            assert lo(rest)>=0
            if rest!=Z:sv[a,t]=rest
    return sv
def mass(row):
    x={sumv(v for (c,y),v in row.items()if c in '*-'+a)for a in A}
    assert len(x)==1
    return x.pop()
def qrank(raw,qs=True):
    # Rank of response on the tangent space by 3x3 fraction-free elimination.
    rows={}
    for (a,y),v in raw.items():
        for j in (A if a=='*' else a):put(rows,(j,y),v)
    piv={}
    for v in rows.values():
        u=v[5:] if qs else v[1:5]
        r=tuple(t-u[-1] for t in u[:-1])
        for j in sorted(piv):
            if r[j]:r=sub(mul(r,piv[j][j]),mul(piv[j],r[j]))
        if any(r):piv[next(k for k,u in enumerate(r)if u)]=r
    return len(piv)
def singleton(r):
    return sumv(v for (a,y),v in r.items()if a=='-')
@cache
def law(z):
    # Direct forced law. Use binomials at fixed histories, with all five arrival cases separated.
    def h(t):return prod(comb(z.count(a),t.count(a))for a in A)
    phi=min(h(x)for x in U.values())
    sk={('*',y):v for y in Y if (v:=h(y)+phi*(y==A))}
    rd={(a,t):v for t in V for a in A if (v:=h(t)-phi*(t==U[a]))}
    return sk|rd,comb(len(z),4)-5*phi,comb(len(z)+1,5)
def profile(w,b,fp):
    # Direct affine form for 2016*deficit.
    if len(set(w))==5:
        r,=[i for i in A if w.count(i)==2]
        if r=='0':return c(136 if b=='0' else 24)
        if b!=r:return Z
        return c(64 if w[-1] in ('0',r)else 32)
    t=w.count('0')
    if len(set(w))!=4 or t<2:return Z
    i,=[m for m in I if m not in w]
    dz=[0]*9
    dx=8*t;dq=2*t*(b=='0')
    dz[0]=t*(16 if b=='0' else (7 if b==i else 8)) +(dx*fp[int(i)-1]if fp else Q(dx,4))+Q(dq,4)
    for j in I:
        if not fp:dz[int(j)]=dx*(Q(int(i==j))-Q(1,4))
        dz[int(j)+4]=dq*(Q(int(i==j))-Q(1,4))
    return tuple(dz)
def checked(z,raw,D):
    law0,best,div=law(word(z))
    out={};pr=0
    for (a,t),v in raw.items():
        if a=='-':
            for j in A:put(out,(j,t),v)
        else:put(out,(a,t),v)
    assert set(out)==set(law0)
    assert all(v==c(law0[k]*(D//div))for k,v in out.items())and D%div==0
    return sub(c(best*(D//div)),singleton(raw))
def phi_masks(r):
    return all(len({a for a in A if (a,t)in r})<5 for t in {t for a,t in r if a in A})
def Lrows(doc,axes,D):
    def scale(p):
        t=D*Q(p)
        assert t.denominator==1
        return int(t)
    # Corrections indexed exactly as machine files.
    defs={}
    for typ,i,a,j,*r in axes:
        k=(typ,i,SS[1+a],j)
        assert k not in defs
        r=tuple(map(scale,r));assert sum(r[:4])==sum(r[4:])==0 and any(r)
        defs[k]=r
    layers=[];lnks=[];qh=[];ph=[];move=[]
    for level,layer in enumerate(doc['layers']):
        R={};T={}
        for i,z in enumerate(layer):
            def raw(prefix):
                raw={}
                for a,d in zip(SS,[z[prefix+'skip'],*z[prefix+'read']],strict=True):
                    for key,v in d.items():
                        j=int(key);r=(scale(v),*(defs.pop((level-1,i,a,j),(0,)*8)if (level==2 or level==1 and prefix)else(0,)*8))
                        assert lo(r)>=0
                        raw[a,j if prefix else Y[j]]=r
                        if prefix and not fixed(r):move.append((i,a,j))
                return raw
            a=raw('');R[i]=dec(a)
            if level==2:
                qh.append(qrank(a));ph.append(qrank(a,False))
            assert mass(R[i])==c(D)
            if level<2:
                r=raw('next_')
                assert mass(r)==c(D)
                for b in SS:
                    T[i,b]={j:x for (a,j),x in r.items()if a==b}
                assert sumv(T[i,'*'].values())==sumv(x for (tag,y),x in R[i].items()if tag=='*')
        layers.append(R);lnks.append(T)
    assert not defs
    for t,rows in enumerate(lnks[:2]):
        assert set(j for rr in rows.values()for j,w in rr.items()if lo(w)>0)==set(layers[t+1])
    return layers,lnks,qh,ph,move
def audit(name,fp):
    doc=read(DIR/(name+'.json'));axes=read(DIR/(name+'-axes.json'))
    assert base['layers'][0]==doc['layers'][0]
    D=lcm(2016,*(Q(t).denominator for layer in doc['layers']for r in layer for k,v in r.items()for m in ([v]if 'skip'in k else v)for t in m.values()),*(Q(t).denominator for _,_,_,_,*ss in axes for t in ss))
    (first,middle,last),(T0,T1,_),qh,ph,moving=Lrows(doc,axes,D)
    print('scale',D,'q-varying labels',[j for j,t in enumerate(qh)if t], 'ranks',Counter(qh),'p ranks',Counter(ph),'moving',moving)
    assert sorted(set(qh))==[0,3]and sum(map(bool,qh))==8
    assert sum(bool(a or b)for a,b in zip(qh,ph))==(8 if fp else len(last)-166)
    assert sorted(moving)==([(45,'*',j)for j in (129,130,131)]if name=='one186' else [])
    nonpure=set()
    for j,r in last.items():
        free=sumv(t for (a,y),t in r.items() if a=='0'or(a=='*'and y==A))
        if free!=Z:assert lo(free)>0;nonpure.add(j)
    assert nonpure=={49,153,154,155,156,157,158,162,163,164,165}|set(range(166,min(186,len(last))))
    rows={a:mix(last,t)for a,t in T1.items()}
    assert len(rows)==1074
    if not fp:assert all(phi_masks(z)for z in rows.values())
    assert len(T0)==126*6 and len(T1)==179*6
    if not fp:
        big=select(base,doc)
        assert {k for k in big if any(not fixed(x)for x in rows[k].values())}=={(45,'*')}
        for j in (129,130,131):assert list(last[j].values())==[c(D)]
        for idx,v,values in [(129,'0023',(2,1,3,0)),(130,'0024',(7,8,4,8)),(131,'0034',(3,3,5,4))]:
            w=rows[45,'*']['-',v]
            assert not any(w[5:])
            assert all((w[0]+w[i])*69==D**2*t for i,t in enumerate(values,1))
            if name=='one186':assert mul(T1[45,'*'][idx],D)==w
        assert mass(rows[45,'*'])==c(8*D**2//23)
        for i in I:
            Ri=[rows[K[i]+1,a]for a in I if a!=i]
            assert all({k:v for k,v in rr.items() if k[0]in A}=={k:v for k,v in Ri[0].items()if k[0]in A} for rr in Ri)
            j=165+5*int(i)
            assert all(T1[K[i]+1,a][j]==c((2,3,5,5)[int(i)-1]*D//69)for a in I if a!=i)
            assert not any(a=='*' for a,t in last[j])
            assert all(t.startswith('00')for a,t in last[j]if a=='-')
            prep=singleton(last[j]);print('i',i,'fifth label',j,'prepared',tuple(Q(x,D)for x in prep)if not fixed(prep)else Q(prep[0],D))
            assert (prep==Z)==(i=='1')
            for k in I:
                if i==k:continue
                xx=rows[K[i],'*'][i,E(i,k)]
                assert not any(xx[5:])
                assert all(123*(xx[0]+xx[int(t)])==4*int(t in (i,k))*D**2 for t in I)
    old=base['layers'][1]
    new=doc['layers'][1]
    assert sum((u['read'],u['skip'])!=(v['read'],v['skip']) for u,v in zip(old,new,strict=True))==48
    assert sum(sum(map(Q,u['skip'].values()))!=sum(map(Q,v['skip'].values())) for u,v in zip(old,new,strict=True))==34
    assert len(last)==int(name[-3:])
    assert all((typ==1 and i>=166)or(typ==0 and i==45 and a==-1 and j in (129,130,131)) for typ,i,a,j,*r in axes)
    if fp:assert all(not any(map(Q,v[:4]))for t,i,a,j,*v in axes)
    total=Z;peak=0;worst=0
    for idx,h in enumerate(Y):
        assert checked(h,first[idx],D)==Z
        n=5*120//prod(factorial(h.count(c1))for c1 in A)
        for a in A:
            mu=Counter(T0[idx,'*'])
            for j,v in T0[idx,a].items():put(mu,j,v)
            assert checked(h+a,mix(middle,mu),D**2)==Z
            for b in A:
                sum0={}
                for j,u in mu.items():
                    assert fixed(u)
                    for tag in ('*',b):
                        for k,v in rows[j,tag].items():put(sum0,k,mul(v,u[0]))
                loss=checked(h+a+b,sum0,D**3)
                assert mul(loss,2016)==mul(profile(h+a,b,fp),D**3)
                total=add(total,mul(loss,n))
                peak=max(peak,lo(loss));worst=max(worst,-lo(mul(loss,-1)))
    assert total==c(Q(48,15625)*5**8*D**3) and peak==worst==Q(17,252)*D**3
    print('PASS',name,'126+630+3150 joint laws, 0 earlier deficits, affine profile mean 48/15625, peak 17/252, pure',len(last)-len(nonpure))
    return D,last,T1,rows
if __name__=='__main__':
    print(sys.version,platform.platform(),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    D,last,T,rows=audit('one186',None)
    D2,_,_,rr=audit('static187',None)
    assert D==D2 and rr==rows
    print('PASS all 1074 prescribed affine branch laws, including preparation')
    audit('staticStar185',(0,1,0,0))
    audit('staticPath185',(Q(1,2),Q(1,2),0,0))
