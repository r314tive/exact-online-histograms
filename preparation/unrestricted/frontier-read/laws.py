"""Independent exact checks of branch identities, table and support counts."""
from pathlib import Path
import runpy
globals().update((k,v) for k,v in runpy.run_path(str(Path(__file__).with_name('readcheck.py'))).items() if not k.startswith('__'))
def decomp(raw):
    assert min(raw.values(),default=1)>=0
    S={(c,y):x for (c,y),x in raw.items() if c==-1 and x}
    assert all(c==-1 or c in y for (c,y),x in raw.items() if x)
    R0=defaultdict(dict)
    for (c,y),x in raw.items():
        if c>=0 and x:
            t=list(y); t.remove(c)
            R0[tuple(t)][c]=x
    out=dict(S)
    for v,a in R0.items():
        z=min(a.get(c,0) for c in A)
        if z:out[-2,v]=z
        for c,x in a.items():
            if x!=z:out[c,v]=x-z
    return out
def mass(row):
    sums={sum(x for (a,y),x in row.items() if a<0 or a==c) for c in A}
    assert len(sums)==1
    return sums.pop()
def normalized(row):return combine([(Q(1,mass(row)),row)])
def at(row,c):return {v:x for (a,v),x in row.items() if a==c and x}
def outputs(row,c):return both(at(row,-1),{word(c,*v):x for v,x in both(at(row,-2),at(row,c)).items()})
def checklaw(row):
    assert min(row.values(),default=0)>=0
    assert not set.intersection(*(set(at(row,c)) for c in A))
    assert not set.intersection(*({word(c,*v) for v in both(at(row,-2),at(row,c))} for c in A))
    return mass(row)
def vertex(l,p,q):
    corrections={k:a[p-1]+a[q+3] for k,a in incr[l].items()}
    return decomp(both(base[l],corrections))
def branch(rows):
    return {z:combine((56*x,rows[l]) for l,x in w.items()) for z,w in L.items() if w}
central={l:decomp(base[l]) for l in labels}
refrows=branch(central)
assert all(checklaw(row)==1 for row in central.values())
assert all(checklaw(row)==56*sum(L[z].values()) for z,row in refrows.items())
b=dict(zip(I,(2,1,4,3))); h=dict(zip(I,(3,4,1,2))); uidx={i:omit(i,b[i],h[i])[0] for i in I}
Bi={i:(word(i,i,h[i],uidx[i]),word(0,i,i,uidx[i])) for i in I}
Bset=set().union(*Bi.values()); Zset={word(i,*U[b[i]]) for i in I}
W={(i,c,j):int(i==j) if i!=c else Q(int(j in omit(i)),len(omit(i))) for i,c,j in product(A,repeat=3)}
def constants():
    tab=[]
    for y in Y:
        row=Counter({(-1,y):1})
        for r0 in range(5):
            v=y[:r0]+y[r0+1:]
            if len(set(v))<3 or (v in Bset and y not in Zset):
                row[-2,v]+=Q(1,3)
        tab.append(normalized(row))
    tab.extend({(-2,v):1} for v in X if len(set(v))>=3 and v not in Bset)
    assert len(tab)==153
    tab.extend({(-2,v):Q(1,2) for v in Bi[i]} for i in I)
    tab.extend(clean({(c,U[j]):W[i,c,j] for c in A for j in A}) for i in A)
    for g in (0,1):
        for i in I:
            row={(-1,word(i,*U[k])):1 for k in (0,h[i])}
            for c,j in product(A,repeat=2):
                row[c,U[j]]=Q(2,9)*(int(c!=j)-W[i,c,j]) if g==0 else Q(4,9)*(int(c==j) if c!=i else W[i,c,j])
            tab.append(normalized(clean(row)))
    assert len(tab)==170 and all(x==central[l] for l,x in enumerate(tab))
    print('PASS 170 constant formulas and center',flush=True)
def AandD(i,p):
    def arc(x,y,c):return int(x!=c)*(p[y]+p[x]*int(y==c))
    D={}; Ar={}
    for j in omit(i):
        for row,x,y in [(D,j,i),(Ar,i,j)]:
            for c in I:row[c,V(i,j)]=2*arc(x,y,c)
            row[0,V(i,j)]=sum((2*arc(x,y,c) for c in I),Q())/4
            row[-2,V(i,j)]=Q(3,2)-row[0,V(i,j)]
    for c in I:D[c,U[i]]=2*int(i!=c);Ar[c,U[i]]=2*int(i==c)
    D[0,U[i]]=Q(3,2);Ar[0,U[i]]=Q(1,2)
    assert mass(D)==6 and mass(Ar)==5
    return clean(D),clean(Ar)
def moving(rows,p):
    for i in I:
        t=170+5*(i-1)
        uses=[{M(i):24/alpha},{N(i):Q(65,2)/alpha},{P(i):45/beta},{Qb(i):45/beta},{N(i):5/alpha,**{(s[i]+1,j):5/beta for j in omit(i)}}]
        for j,expect in enumerate(uses):
            assert {z:56*w[t+j] for z,w in L.items() if t+j in w}==expect
        D0,A0=AandD(i,dict.fromkeys(I,Q(1,4)))
        Ds=combine([(24,central[t]),(-1,D0)])
        As=combine([(45,central[t+3]),(-1,A0)])
        assert min(Ds.values())>=0 and {k:x for k,x in As.items() if x<0}=={(c,U[i]):-Q(1,2) for c in (0,i)}
        D,Ar=AandD(i,p)
        assert rows[t]==normalized(both(Ds,D)) and rows[t+3]==normalized(both(As,Ar)) and rows[t+4]==normalized(Ar)
        assert all(not any(a[:4]) for l in (t+1,t+2) for a in incr[l].values())
def ordinary(refrows):
    Xproj=lambda row:clean({(c,v):x for (c,v),x in row.items() if c>=0 or (c==-1 and v==A)})
    def func(row):
        def delta(v):
            return 3*row.get((-2,v),0)-sum((1+v.count(c))*row.get((-1,word(c,*v)),0) for c in A)
        return tuple(delta(Bi[i][0])-delta(Bi[i][1]) for i in I)
    ex=lambda i:word(i,*U[0])
    alt=lambda i:word(i,*U[h[i]])
    simple={z for z,row in refrows.items() if set(L[z])<=set(range(157))-{49} and not any(ex(i) in at(row,-1) and alt(i) in at(row,-1) for i in I)}
    all_empty={z for z,r0 in L.items() if not r0}
    assert len(simple)==923 and len(all_empty)==28 and all(t==-1 for s0,t in all_empty)
    print("ordinary selection among positive branches",len(simple),"including zero branches by vacuity",len(simple|all_empty))
    assert len(simple|all_empty)==951
    assert rank([refrows[z] for z in simple])==156
    assert all(not Xproj(refrows[z]) and func(refrows[z])==(0,0,0,0) for z in simple)
    z0=(75,-1)
    Z=dict(zip(I,((65,2),(88,1),(73,4),(76,3))))
    Zp={i:(Z[i][0]+1,Z[i][1]) for i in I}
    groups=simple|set(Z.values())|set(Zp.values())|{z0,(22,4)}|{(75,i) for i in I}|{(132+2*i,-1) for i in I}
    for i in I:
        r0=refrows[Z[i]]
        assert r0[-1,ex(i)]==6
        assert not Bset.intersection(at(r0,-2))
        assert all(func({(-1,y):1})==tuple(-int(y==ex(i) and j==i) for j in I) for y in at(r0,-1) if y not in (A,alt(i)))
        assert all(ex(i) not in at(refrows[z],-1) for z in [z0]+[f[j] for j in omit(i) for f in [Z,Zp]])
        assert not Xproj(combine([(56,refrows[Z[i]]),(41,refrows[Zp[i]]),(-Q(224,3),refrows[z0])]))
    image=[refrows[(22,4)],refrows[z0]]+[combine([(Q(3,4),refrows[(75,i)]),(Q(9,8),refrows[(132+2*i,-1)])]) for i in I]
    assert rank(list(map(Xproj,image)))==6
    assert all(set(at(refrows[z],c)) <= allU-{U[c]} for z in groups for c in A)
    nn={(119,1),(129,2),(132,3),(141,4)}
    assert all(set(at(refrows[z],0))=={U[0]} and set(at(refrows[z],c))<=allU for z in nn for c in A)
    assert rank([{j:refrows[z].get((j,U[j]),0) for j in I} for z in nn])==4
    print('PASS ordinary rows, three exact ranks 156 6 4 and support tests on',len(groups|nn),'branches',flush=True)
    return groups|nn
def special(rr,ordinaryset,p,q,full=False):
    support=lambda z,c:set(at(rr[z],c))
    f=lambda z:sum(at(rr[z],0).values())
    val=lambda z,c,v:rr[z].get((c,v),0)
    if full:
        disj=lambda x,y:any(support(x,c).isdisjoint(support(y,c)) for c in A)
        mr=[g(i) for i in I for g in (M,R)]
        nq=[g(i) for i in I for g in (N,P)]
        assert all(disj(x,y) for group in (mr,nq) for x,y in pairs(group,2))
        assert all(disj(x,y) for x in mr for y in ordinaryset)
        assert all(allT.isdisjoint(support(z,c)) for z in ordinaryset.union(mr,{Qb(i) for i in I}) for c in A)
    for i in I:
        ri=R(i); qi=Qb(i); mi=M(i)
        assert all(at(rr[ri],c)==at(rr[(s[i]+1,j)],c) for j in omit(i) for c in A)
        assert beta*f(ri)==2 and beta*val(ri,i,U[i])==2 and beta*val(ri,0,U[i])==Q(1,2)
        assert not val(qi,0,U[0]) and not val(qi,0,U[i]) and beta*val(qi,i,U[i])==Q(3,2)
        assert not (support(qi,i)&allV)
        assert all(support(qi,c)&allV <= {V(i,j) for j in omit(i)} for c in A)
        assert alpha*f(mi)==2+4*p[i] and support(mi,i)<={V(i,j) for j in omit(i)}
        for j in omit(i):
            assert alpha*val(mi,i,V(i,j))==2*(p[i]+p[j])
            assert U[j] not in support(qi,j)
            assert all(V(i,j) not in support(Qb(t),j) and U[i] not in support(Qb(t),i) for t in omit(i))
            assert all(V(i,j) not in support(M(t),j) for t in omit(j))
            assert support(M(j),i)&support(qi,i)<={U[j]} and alpha*val(M(j),i,U[j])==2
            for c in omit(i):
                assert beta*val(qi,c,V(i,j))==beta*val(ri,c,V(i,j))==2*(p[j]+int(j==c)*p[i])
            for t in omit(i,j):
                assert alpha*val(N(i),j,T(t))==beta*val(P(i),i,T(t))==1-q[t]
def checkall():
    constants()
    org=ordinary(refrows)
    unif=dict.fromkeys(I,Q(1,4))
    moving(central,unif)
    special(refrows,org,unif,unif,True)
    vertices={}
    for i,j in product(I,repeat=2):
        p={k:Q(i==k) for k in I};q={k:Q(j==k) for k in I}
        rows={l:vertex(l,i,j) for l in labels}
        vertices[i,j]=rows
        assert all(checklaw(row)==1 for row in rows.values())
        moving(rows,p)
        rr=branch(rows)
        assert all(checklaw(row)==56*sum(L[z].values()) for z,row in rr.items())
        assert all(rr[z]==refrows[z] for z in org)
        special(rr,org,p,q)
    assert all(combine((Q(1,16),rows[l]) for rows in vertices.values())==central[l] for l in labels)
    delta=lambda x,y:Q(sum(map(abs,combine(((1,x),(-1,y))).values())),2)
    for target,m in [('p',Q(3,10)),('q',Q(7,65))]:
        slopes={}
        for l in labels:
            rows=[vertices[i,1][l] if target=='p' else vertices[1,i][l] for i in I]
            slopes[l]=max(delta(outputs(a,c),outputs(b1,c)) for a,b1 in pairs(rows,2) for c in A)
        print('vertex slopes',target,Counter(slopes.values()))
        assert max(slopes.values())==m
    print('PASS moving rows, preparation and residual supports at the uniform pair and 16 vertices')
if __name__=='__main__':checkall()
