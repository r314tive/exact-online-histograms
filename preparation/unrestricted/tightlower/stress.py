"""Audit support facts and test dimension inequalities on new upper certificates.
The old exact unsymmetrised elimination is reused, not independently reimplemented.
No table is used to establish a lower bound. Run python3 -IBS stress.py.
"""
import os,runpy,hashlib,json,sys,platform
from pathlib import Path
from collections import Counter
from itertools import permutations,combinations,product
from fractions import Fraction as Q
from functools import cache
if not __debug__:raise SystemExit('Run with assertions enabled')
root=Path(__file__).resolve().parents[1]
src=root/'blind184/verify.py'
print('Starting input',hashlib.sha256(src.read_bytes()).hexdigest(),src.relative_to(root))
ref=runpy.run_path(str(src))
for name in '''A I J0 S P K U E B L H J1 J2 Dt y D X3 n a q pairs tuples star edge
    MT NT FMN base22 HB big support off tags sp cell sk ps var idx forced unit
    sumrows check footprint fixed agg sub prepared powerset rank word X Y nodup'''.split():
    globals()[name]=ref[name]
print('End of inherited verifications. New tests below')
@cache
def atom(t,w):
    if t==P:return {w:3} if w in X3 else {}
    if t!=S:return {}
    return {v:-m for v,m in Counter(w[:k]+w[k+1:] for k in range(5)).items() if v in X3}
@cache
def form(r,v):
    return sumrows((atom(t,w).get(v,0),cell(r,t,w)) for t,w in sp(r))
@cache
def at(i,p,h):
    assert i in I and len({i,p,h})==3
    return word(i,U[p].replace(h,''))
def skip(i,p):return S,y(i,p)
def local(i):
    return {skip(i,p)for p in U[i]}|{(P,at(i,p,h))for p,h in combinations(U[i],2)}
def near(i,j):
    return {skip(i,j)}|{(P,at(i,j,h))for h in U[i] if h!=j}
def zz(i,p):
    return tuple((s,p)for s in (NT[i] if p=='0' else (MT[i][p],MT[i][p]+1)))
def mm(i,p):return tuple((s,J0)for s,v in zz(i,p))
def mult(R,t,w):return sumrows((c,cell(r,t,w))for c,r in R)
def comp(R,v):return sumrows((c,form(r,v))for c,r in R)
def free(R):
    for t,w in [(S,A),*product(A,U.values())]:assert not mult(R,t,w)
Z={i:set().union(*(zz(i,p)for p in U[i])) for i in I}
all59=base22|HB|set.union(*Z.values())
assert len(all59)==59 and all59<=off
assert all(not footprint(r)&D for r in all59-HB)
def blocks(i):return {w for t,w in local(i) if t==P}
bad={word('00',i,i,j) for i,j in pairs}
assert all(not tags(r,S)&bad for r in all59)
assert set.union(*map(blocks,I))==X3-D
stats=Counter()
for i in I:
    assert all(sp(r)==local(i)for r in [E(i),Dt(i)])
    assert all(fixed(form(E(i),v))==3 for v in blocks(i))
    for br in all59:
        if local(i)&sp(br):
            assert br in Z[i]|{E(i),Dt(i)}|{L(j,k)for j,k in pairs if i in (j,k)}
    for br in Z[i]|{E(i)}:
        # External answers with no local coordinates are harmless.
        assert all(not atom(*tw) for tw in sp(br)-local(i))
        for pr in big:
            intr=sp(pr)&sp(br)&local(i)
            if intr:
                stats['star intersections']+=1
                assert any(intr<=near(i,h) for h in U[i])
    for p in U[i]:
        assert atom(*skip(i,p))=={at(i,p,j):-1 for j in U[i]if j!=p}
        mr=list(zip((56,41),mm(i,p)));zr=list(zip((56,41),zz(i,p)))
        assert all(br in big and not footprint(br)&D for c,br in mr)
        free(zr+[(-Q(224,3),J2)])
        assert all(not comp(zr+mr,v)for v in X3)
        s=mult(zr,*skip(i,p))
        for h in U[i]:
            if h==p: continue
            v=at(i,p,h); j,l=sorted(set(U[i])-{h,p})
            check((1,mult(zr,*skip(i,h))),(-336,unit))
            check((3,mult(zr,P,v)),(-336,unit),(-1,s),(1,comp(mr,v)))
            r=zz(i,p)[1]
            check((1,comp(mr,at(i,p,j))),(1,comp(mr,at(i,p,l))),
                    (-168,unit),(-5,s),(-123,ps(r,U[p])),(-123,ps((r[0],h),v)))
            stats['M pair budgets']+=1
    for j,l,h in permutations(set(I)-{i}):
        rr=L(i,l)
        assert fixed(sk(rr,y(i,j)))==2
        for pr in big:
            intr=sp(pr)&sp(rr)
            if skip(i,j) not in intr:continue
            assert intr<={skip(i,j),(P,U[j]),(P,n(i,j)),(P,a(i,l))}
            assert all(not atom(*tw) for tw in intr-local(i))
            assert (P,at(i,j,l)) not in intr
            stats['L intersections']+=1
        assert local(i).isdisjoint(local(j))
        assert not any(sp(rr)&sp(L(i,h))&local(t)for t in I if t!=i)
        assert all(footprint((K[j]+u,i))<=blocks(i)for u in [2,3,4,5])
        assert footprint((K[j],i))<=blocks(i)|star[j]
        for r in [B(i),(K[j],i)]:
            assert {(t,w):atom(t,w)[edge(i,j)]for t,w in sp(r) if edge(i,j)in atom(t,w)}=={(S,q[j]):-1}
        # In B_i intersect B_j, at [il],[jl],[ij] only q_l can contribute.
        shared=sp(B(i))&sp(B(j))
        for v in (edge(i,l),edge(j,l)):
            assert {(t,w):atom(t,w)[v]for t,w in shared if v in atom(t,w)}=={(S,q[l]):-1}
        assert not any(edge(i,j) in atom(t,w) for t,w in shared)
        assert all(not atom(t,w)or w==q[l] for t,w in shared&sp(B(h)))
        stats['three-centre pin tests']+=1
for i,j in combinations(I,2):
    free([(1,L(i,j)),(1,L(j,i)),(1,Dt(i)),(1,Dt(j)),(Q(2,3),E(i)),(Q(2,3),E(j)),(-Q(5,21),J1),(-Q(4,9),J2)])
assert not any(atom(t,w)for t,w in set.intersection(*(sp(B(i)) for i in I)))
assert all({v for tw in sp(r)for v in atom(*tw)}==footprint(r) for r in support)
for z in sub:
    sy,py=agg[z];ee=py.keys()&D
    assert (not sy.keys()&set(q.values()) if len(ee)<2 else not py.keys()&(X3-D) and not sy.keys()&bad)
    assert any(ee<=star[i]for i in I)
assert stats['star intersections']==6120
print('PASS local and physical support certificates',dict(stats))
# Additional refinement at m=148. Recheck all terms before specializing
# the individual skip masses and zeroing the four crossing edges.
for i,l,j,k in tuples:
    rb=(K[i]+1,l)
    terms=[(672,unit),(276,ps(rb,word('00',j,k))),(246,ps(B(l),word('00',i,l))),
           (276,ps((K[i]+1,i),U[i])),(369,ps((K[l],J0),word('00',j,k)))]
    for h,c in [(l,123),(j,369),(k,369)]:
        terms += [(-c,var[K[h]]),(c*Q(896,41),unit)]
    for x,r in [(j,k),(k,j)]:
        target=word('00',l,x)
        vbad=word('00',l,l,x)
        assert not any((S,vbad) in sp((K[h]+1,v)) for h,v in pairs if v!=l)
        terms += [(690,ps(rb,target)),(-460,sk(rb,vbad))]
        for c,br,v in [(138,(K[i]+1,J0),target),(123,(K[i],l),target),
                       (-82,(K[r],l),target),(328,(K[r],l),word('00',i,x))]:
            assert br in big and v in D-{edge(i,l),edge(j,k)}
            terms.append((c,form(br,v)))
    check(*terms)
    assert sumrows(terms+[(1,unit)])
print('PASS extra m=148 obstruction, all 24 full identities with individual skip and crossing terms, distinct partner skip supports')
# Independent decoding of the dimensions of each actual label factorization.
def load(name):
    f=root/'refute180/step186'/(name+'.json')
    b=f.read_bytes()
    print('SHA256',hashlib.sha256(b).hexdigest(),f.name)
    return json.loads(b,object_pairs_hook=nodup)
def decode(label):
    S0={Y[int(k)]:Q(m) for k,m in label['skip'].items()}
    Read={c:{Y[int(k)].replace(c,'',1):Q(m) for k,m in r.items()} for c,r in zip(A,label['read'],strict=True)}
    assert all(len(v)==4 for r in Read.values() for v in r)
    prep={v:min(Read[c][v]for c in A) for v in set.intersection(*(set(r)for r in Read.values()))}
    out={(S,w):m for w,m in S0.items()}|{(P,w):m for w,m in prep.items()}
    for c,r in Read.items():
        assert sum(r.values())+sum(S0.values())==1
        for v,u in r.items():
            if u>prep.get(v,0):out[c,v]=u-prep.get(v,0)
    return out
def lift(doc,axes,a,b):
    # Copy only the middle and terminal layers.
    _,T,R=json.loads(json.dumps(doc['layers']))
    for f,i,c,j,*xs in axes:
        rk=(T,R)[f][i];pref='' if f else 'next_'
        r=rk[pref+'skip'] if c==-1 else rk[pref+'read'][c]
        v=Q(r.get(str(j),0))+(Q(xs[a]) if a is not None else Q())+(Q(xs[4+b]) if b is not None else Q())
        assert 0<=v<=1
        if v:r[str(j)]=str(v)
        else:r.pop(str(j),None)
    return T,list(map(decode,R))
def stress(T,R,eta):
    def coeff(br):
        s,t=br
        return {int(k):Q(v)*56 for k,v in (T[s]['next_skip']if t==J0 else T[s]['next_read'][int(t)]).items()if Q(v)}
    def used(group):return set().union(*(set(coeff(r))for r in group))
    PP=used(big);others=used(all59)-PP
    # Compare the terminal factorization to every coordinate of the lower
    # proof. Test the reduced equality system directly, after fixing k on
    # the actual state rows. Forced zero checks are separate from equations.
    raw={-1:Q(1)}
    for si,row in enumerate(T):
        skip_mass=sum(Q(m)for m in row['skip'].values())
        assert skip_mass*56==sum(coeff((si,J0)).values())
        if si in K.values():assert skip_mass*56==Q(896,41)
        if skip_mass: raw[si]=56*skip_mass
        for c in A:
            assert (1-skip_mass)*56==sum(coeff((si,c)).values())
    for r in support:
        for (t,w),x in sumrows((w,R[j])for j,w in coeff(r).items()).items():
            raw[idx[r,t,w]]=x
    assert not raw.keys()&forced
    assert all(sum(x*raw[j]for j,x in row.items()if j in raw)==0 for row in ref['matrix'].values())
    # Since these are an echelon basis of all 57799 original equalities,
    # this check is exact, with no numerical tolerance.
    for (past,c),mu in ref['laws'].items():
        z=word(past,c)
        target={y:32*r for (t,y),r in ref['law'](z)[0].items() if t==S}
        got=sumrows((n0,{Y[int(k)]:Q(v) for k,v in T[si]['skip'].items()}) for si,n0 in mu)
        assert got==target
    assert all(not set(R[j])-support[r] for r in support for j in coeff(r))
    assert all(not coeff(r) for r in set(ref['avail'])-set(support))
    de=[sumrows((m,atom(t,w))for (t,w),m in row.items()) for row in R]
    phys=[set().union(*(set(atom(t,w)) for t,w in row))&D for row in R]
    df=lambda j:{v:t for v,t in de[j].items() if v in D}
    def combo(weights,rr):
        return sumrows((m*w,de[j])for m,r in zip(weights,rr,strict=True)for j,w in coeff(r).items())
    d=[]
    for i in I:
        rows=[combo((56,41),mm(i,p))for p in U[i]]
        for j in set(I)-{i}:
            rows.append(combo((-1,)*3,[(K[j]+v,i)for v in (3,4,5)]))
            for l in set(I)-{i,j}:
                rows.extend(de[k]for k in PP&used({L(i,l)})if skip(i,j)in R[k])
        rows.extend(de[k]for k in PP&used(Z[i]|{E(i)}))
        assert all(r.keys()<=blocks(i) for r in rows)
        d.append(rank(rows))
    RI={i for i,h in zip(I,d,strict=True)if h==3}
    rb=set().union(*(blocks(i) for i in RI))
    QQ={j for j in PP if not de[j].keys()&rb}
    ax=set().union(*(set(df(j)) for j in QQ if len(df(j))==1))
    def psi(j):
        dd=df(j)
        p0={(0,k):m for k,m in dd.items()}
        for k,m in dd.items():
            if k in ax:p0[1,k]=m
            elif len(dd)>1:
                h,=[i for i in I if dd.keys()<=star[i]]
                p0[2,h,k]=m
            else:
                for i in I:
                    if (S,q[i])in R[j]:p0[2,i,k]=m
        if len(phys[j])>=2 and any((S,v)in R[j]for v in bad):p0[3,j]=1
        return p0
    z=len({j for j in others&used(HB)if df(j)})
    dim=rank(psi(j)for j in QQ)
    h=rank(df(j)for j in QQ)
    dp=rank({(4,v):t for v,t in de[j].items()if v in rb}for j in PP)
    Dp=rank(psi(j)|{(4,v):t for v,t in de[j].items()if v in rb}for j in PP)-dp
    assert len(others)>=6+z+sum(v<=4 for v in d)
    assert len(PP)>=130+dp+Dp+sum(v for v in d if v>=4)
    assert len(R)>=len(PP)+len(others)+23+eta
    assert dp>=5*len(RI) and Dp>=dim>=h
    assert len(R)>=185+eta+d.count(6)
    return (len(PP),len(others),sum((S,A)not in r and all(t in (S,P)for t,w in r)for r in R),tuple(d),z,h,dim,dp,Dp,len(ax),len(R)-len(PP)-len(others))
for name in ['one186','staticStar185','staticPath185','static187']:
    main=load(name);axes=load(name+'-axes')
    grid=[(None,None)]+(list(product(range(4),repeat=2))if not name.endswith('185')else[(None,j)for j in range(4)])
    census=Counter(stress(*lift(main,axes,i,j),int(not name.endswith('185') and i is None))for i,j in grid)
    print(name,'(m,n,pure,d,z,h,D,dprime,Dprime,axes,separate)',sorted(census.items()))
print('PASS stress test of lower-bound quantities on four upper tables and all interpolation vertices (44 total).')
print('PASS 44 x 9024 physical equality basis rows, forced zeros, all 630 seventh-stop skip laws per table and individual skip masses.')
