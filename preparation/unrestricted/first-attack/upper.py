"""Direct tests of the averaged construction. Does not read branch certificates."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('uppercore.py'))).items()if not k.startswith('_')})
k=lambda i:171+5*(i-1)
def transposition(i):
    p=list(A)
    p[1],p[i]=p[i],p[1]
    return tuple(p)
C4=[transposition(i)for i in I]
assert len(coeff)==20 and len(tx)==1049
for s,dic in coeff.items():
    for (c,j),row in dic.items():
        assert str(j)in(case['layers'][2][s]['skip']if c<0 else case['layers'][2][s]['read'][c])
        assert (any(row[:4]),any(row[4:]))==((True,False)if (s-171)%5 in [0,3,4]else(False,True))
assert len(axes)==290
def tag(s,p):
    if s<161:return invariant[fkey(sx(L[s],p))]
    if s<165:return 160+p[s-160]
    if s<171:return s if p[1]==1 else 191+6*(p[1]-2)+(s-165)
    t,r=divmod(s-171,5)
    return k(p[t+1])+r
invariant={fkey(L[s]):s for s in range(161)}
assert len(invariant)==161
for p in C4:
    t={s:tag(s,p)for s in range(191)}
    assert len(set(t.values()))==191
    assert {shift(ab,p):{t[s]:v for s,v in row.items()if 161<=s<165 or s>=171}
            for ab,row in tx.items()}=={ab:{s:v for s,v in row.items()if 161<=s<165 or s>=171}
            for ab,row in tx.items()}
# Transition columns of the 4 diagonals and the 20 exceptional labels are equivariant.
# All earlier labels are merged by response equality. Only 6 are duplicated per new root.
print('PASS 161 invariant response rows, 4+20 equivariant transition columns under four transpositions',flush=True)
def valid(laws,trans):
    assert set(laws)==set().union(*trans.values()) and tx.keys()==trans.keys()
    assert all(mass(row)==1 for row in laws.values())
    for row in laws.values():
        assert all(not all(row[c,v] for c in A) for v in set(y for c,y in row if c>=0))
    assert all(sum(tx[ab].values())==sum(w.values())and min(w.values())>0 for ab,w in trans.items())
@cache
def base(sym,q):
    per=C4 if sym else C4[:1]
    ar=defaultdict(Counter)
    tr=defaultdict(Counter)
    for p in per:
        for i in range(191):
            row=L[i]if i<171 else split(i,0,p[q])
            ar[tag(i,p)].update(sx(row,p))
        for ab,rr in tx.items():
            dest=tr[shift(ab,p)]
            for j,x in rr.items():dest[tag(j,p)]+=x/len(per)
    laws={i:normalized(row)for i,row in ar.items()}
    assert len(laws)==(209 if sym else 191)
    valid(laws,tr)
    return laws,tr
def stars(p):
    return Counter({(i,j,c):p[j]+int(c==j)*p[i]for i,j in permutations(I,2)for c in I if i!=c})
def pvec(y):
    d={i:(sum(y[i,j,j]for j in I if j!=i)-1)/D(2) for i in I}
    assert min(d.values())>=0 and sum(d.values())==1
    for i,j in permutations(I,2):
        for c in I:
            assert 0<=y[i,j,c]<=1 and y[i,j,c]+y[j,i,c]==y[i,j,j]
    for i,c in product(I,repeat=2):assert sum(y[i,j,c]for j in I if j!=i)==int(i!=c)
    return d
def core(i,y,sym):
    avg={(s,t):sum(y[s,t,c] for c in I)/D(4) for s,t in permutations(I,2)}
    mm=Counter();aa=Counter()
    for j in I:
        if i==j:continue
        v=V(i,j)
        aa[-2,v]=D(3,2)-2*avg[i,j]
        mm[-2,v]=D(3,2)-2*avg[j,i]
        for c in A:
            aa[c,v]=2*(avg[i,j]if not c and sym else y[i,j,c or 1])
            mm[c,v]=2*(avg[j,i]if not c and sym else y[j,i,c or 1])
    for c in A:
        aa[c,U[i]]=D(1,2)if not c and sym else 2*int((c or 1)==i)
        mm[c,U[i]]=2-aa[c,U[i]]
    assert min(aa.values())>=0 and min(mm.values())>=0
    assert mass(+aa)==5 and mass(+mm)==6
    return +mm,+aa
center=stars({i:D(1,4)for i in I})
def baseline(i,sym,q):
    laws,tr=base(sym,q)
    m,a=core(i,center,sym)
    assert combine((5,laws[k(i)+4]))==a
    mr=combine((24,laws[k(i)]),(-1,m))
    assert mass(mr)==18
    qr=combine((45,laws[k(i)+3]),(-1,a))
    assert {key:x for key,x in qr.items()if x<0}=={(i,U[i]):-D(1,2),**({(0,U[i]):-D(1,2)}if sym else {(0,U[i]):-2}if i==1 else {})}
    return mr,qr
for sym in [True,False]:
    for q in I:
        for i in I:
            assert baseline(i,sym,q)==baseline(i,sym,1)
        assert base(sym,q)[1]==base(sym,1)[1]
print('PASS masses and fixed residuals: Q deficits exactly 1/2 on i and 2*rho_i on zero, all q vertices',flush=True)
def takeout(samples,sym):
    take={}
    for i in I:
        if not sym and i==1:continue
        if all(all(y[i,j,c]==samples[0][i,j,c]for y in samples)for j in I if j!=i for c in I):continue
        fixed=Counter({(i,U[i]):D(1,2)})
        if sym:fixed[0,U[i]]=D(1,2)
        for c in I if sym else A:
            if c==i:continue
            u=D(1,2)
            for j in I:
                if j==i:continue
                val=min(u,2*min(y[i,j,c or 1]for y in samples))
                if val:fixed[c,V(i,j)]=val
                u-=val
            if u:break
        else:
            assert mass(fixed)==D(1,2)
            take[i]=fixed
    return take
def machine(y,sym,q,take):
    labels,tr=base(sym,q)
    labels=labels.copy();tr={ab:r.copy()for ab,r in tr.items()}
    for i in I:
        m,a=core(i,y,sym)
        mm,qq=baseline(i,sym,q)
        labels[k(i)]=normalized(combine((1,m),(1,mm)))
        h=k(i)+4
        if i not in take:
            labels[h]=normalized(a)
            labels[k(i)+3]=normalized(combine((1,a),(1,qq)))
        else:
            fixed=take[i]
            labels[209+i]=normalized(fixed)
            labels[h]=normalized(combine((1,a),(-1,fixed)))
            labels[k(i)+3]=normalized(combine((1,qq),(1,fixed)))
            for row in tr.values():
                if h in row:
                    row[209+i]=row[h]/10
                    row[h]*=D(9,10)
            tr[Q(i)][h]=D(9,2)/beta
            tr[Q(i)][k(i)+3]-=tr[Q(i)][h]
    valid(labels,tr)
    return labels,tr
def check(laws,tr,p,q):
    # Read the normalized labels directly, expand preparation once and accumulate over each past.
    scale=lcm(*(x.denominator for r in laws.values()for x in r.values()))
    den=lcm(*(x.denominator for r in tr.values()for x in r.values()))
    lifted={}
    for i,row in laws.items():
        a=Counter()
        for (c,v),val in row.items():
            x=int(val*scale)
            if c==-2:
                a[-2,()]+=x
                for d in A:a[d,v]+=x
            else:a[c,v]+=x
        lifted[i]=a
    br={ab:combine(*((int(x*den),lifted[i]) for i,x in row.items()))for ab,row in tr.items()}
    sc=672*den*scale
    total=0
    for u,n in groups.items():
        b,z,dist=u
        response=combine(*((m,br[s,t])for s,m in dist for t in [-1,b]if (s,t)in br))
        prep=response.pop((-2,()),0)
        expected,opt=law(z)
        assert len(response)==len(expected)and all(response[key]==sc*k for key,k in expected.items())
        d=6*(opt-D(prep,sc))
        const,delta=dmap[u]
        assert 3*d==const+sum((p[i]if r=='p'else int(q==i))*v for (r,i),v in delta.items())
        total+=d*n
    assert total/(336*5**7)==D(48,15625)
def bare(row):
    # Conditional histogram law given label and c, with no read/skip bit.
    h=Counter()
    for (c,v),x in row.items():
        if c<0:
            for z in A:h[z,v if c==-1 else canon((*v,z))]+=x
        else:h[c,canon((*v,c))]+=x
    return fkey(h)
def moves(fam):
    return sum(len({bare(o[i])for o in fam})>1 for i in fam[0])
def prefix_check():
    for stage,layer in enumerate(case['layers'][:2]):
        raw=[]
        for row in layer:
            r=Counter()
            for c in (-1,*A):
                for j,t in (row['skip']if c<0 else row['read'][c]).items():
                    v=list(Y[int(j)])
                    if c>=0:v.remove(c)
                    r[c,tuple(v)]=D(t)
            assert mass(r)==1
            r[-2,()]=sum(min(r[c,v]for c in A)for v in set(y for c,y in r if c>=0))
            raw.append(r)
        histories=prefix if stage else [(x,((i,672),),0)for i,x in enumerate(Y)]
        for w,dist,_ in histories:
            z=canon(w);want,oracle=law(z)
            got=combine(*((D(m*comb(len(w)+1,5),672),raw[s])for s,m in dist))
            assert got.pop((-2,()),0)==oracle and got==want
    print('PASS 126 and 630 prefix histories, prescribed machine, exact joint laws and full preparation')
def structural():
    for i in I:
        allowed=[{M(i):24/alpha},{N(i):D(65,2)/alpha},{P(i):45/beta},{Q(i):45/beta},
                 {N(i):5/alpha,**{(K[i]+1,c):5/beta for c in I if i!=c}}]
        for j,w in enumerate(allowed):
            assert {ab:r[k(i)+j]for ab,r in tx.items()if k(i)+j in r}==w
    for b,z,dist in groups:
        w=list(z);w.remove(b)
        g=dict(dist)
        a={i:D(g.get(K[i],0),112)/alpha for i in I}
        r={i:D(g.get(K[i]+1,0),112)/beta for i in I}
        if not any(a.values())and not any(r.values()):continue
        if len(set(w))==5:assert set(a.values())=={D(2,3)}and not any(r.values())and w.count(0)==2
        else:
            i,=set(I)-set(w)
            assert a==r=={j:D(w.count(0),3)*int(j==i)for j in I}
    print('PASS all column patterns and prefix weights used in the arbitrary-orientation transfer')
prefix_check();structural()
def audit(samples,sym,expect,width,name):
    take=takeout(samples,sym)
    assert len(take)+(209 if sym else 191)==width
    allq=[];fixed=None
    for q in I:
        sq=[]
        for y in samples:
            lbs,t=machine(y,sym,q,take)
            if fixed is None:fixed=t
            assert fixed==t and len(lbs)==width
            check(lbs,t,pvec(y),q)
            sq.append(lbs)
        assert moves(sq)==expect
        allq.extend(sq)
    assert moves(allq)==expect+8
    for i in lbs:
        union=set().union(*(o[i]for o in allq))
        assert not any(all((c,v)in union for c in A) for v in set(y for c,y in union if c>=0))
    print('PASS',name,'width',width,'fixed-q',expect,'variable-q',expect+8,'shared',sorted(take),'profiles',len(allq),flush=True)
def trees(edges):
    out=Counter()
    for root in I:
        done={root}
        while len(done)<4:
            for a,b in edges:
                if (a in done)!=(b in done):
                    i,j=(a,b)if b in done else (b,a)
                    out[i,j,root]=1
                    done.add(i)
                    break
            else:return None
    return out
def edge(u,v):
    # 2 and 3 are centers. Leaf 1 is the inactive/large leaf in cases 6 and 11.
    return combine(*((p*z,trees([(2,3),(1,i),(4,j)]))
        for i,p in [(2,u),(3,1-u)]for j,z in [(2,v),(3,1-v)]))
if __name__=='__main__':
    samples=[stars({i:D(i==j)for i in I})for j in I]
    for h,y in zip(I,samples):
        for q in I:
            l,r=machine(y,False,q,{})
            assert r==tx and all(l[s]==split(s,h,q)for s in range(191))
    audit(samples,False,12,191,'full p simplex')
    audit([edge(0,0),edge(0,D(3,4))],False,6,194,'edge at 3/8')
    audit([edge(0,0),edge(D(3,4),D(3,4))],True,8,213,'edge at 3/4')
    audit([edge(0,0),edge(1,D(3,4))],False,11,192,'edge at 7/8')
    audit([edge(0,0),edge(1,1)],False,12,191,'edge at 1')
    subset=[stars({i:D(1,16)+D(3,4)*int(i==j) for i in I})for j in I]
    audit(subset,True,8,213,'D=3/4 all positive')
