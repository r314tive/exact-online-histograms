"""Fresh checks on the exposed face, independent of the upper-bound model."""
from pathlib import Path
import runpy, os, sys
assert __debug__
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'rank187'/'premises.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
gamma,omega=Q(45,112),Q(15,112)
def Nz(i):return K[i],0
def Zz(i):return K[i]+2,0
def Pz(i):return K[i]+1,0
def Wz(i):return W[i],0
def pack(i):return [(z[0],0)for v in sorted(notin(i))for z in Z(v,i)]
for i in I:
    # First- and second-parameter identities.
    q=Qb(i);N=Nz(i);Z0=Zz(i);Pr=Pz(i);w=Wz(i);y=skip(i)
    eq((beta,S(h(i),y)),(beta,S(q,y)),(-9,unit))
    eq((beta,P(h(i),U[i])),(beta,P(q,U[i])),(-6,unit))
    eq((beta,S(Pr,y)),(-beta,S(q,y)),(-alpha,S(N,y)),(-omega,S(w,y)))
    eq((beta,P(Pr,U[i])),(gamma,P(Z0,U[i])),(-beta,P(q,U[i])),(-omega,P(w,U[i])))
    eq((alpha,S(N,y)),(gamma,S(Z0,y)),(-9,unit))
    eq((alpha,P(N,U[i])),(gamma,P(Z0,U[i])),(-14,unit))
    assert all(not shared0(z)-star(i) for z in pack(i))
    assert all(z in all854 for z in [h(i),Z0,w,*pack(i),*((K[i]+t,0)for t in range(3,6))])
    assert all(sp[z]==sp[h(i)]for z in [Z0,w,*((K[i]+t,0)for t in range(3,6))])
    for z,b0,t0 in [(Z0,gamma,Q(45,2)),(w,omega,Q(15,2))]:
        eq(*[(b0,(S if c==-1 else P)(z,v))for c,v in sp[z]],(-t0,unit))
    for k0 in star(i)|{y}:
        f=S if k0==y else P
        eq((4,f(Z0,k0)),(-1,f(w,k0)),*((-1,f((K[i]+j0,0),k0))for j0 in (3,4,5)))
    common=set.intersection(sp[N],*(sp[R(i,l)]for l in notin(i)))
    assert {(c,v)for c,v in common if c<0}==sp[h(i)]
    assert not any(c>=0 and v.count(0)>=3 for c,v in common)
    for j in notin(i):
        Tj=word(0,0,0,j)
        for c in A:
            eq((alpha,F(N,c,Tj)),(beta,F(Pr,c,Tj)),(-alpha,F(N,i,Tj)),(-beta,F(Pr,i,Tj)))
        v=V(i,j)
        eq((beta,P(Pr,v)),(alpha,P(N,v)),(-beta,P(q,v)),(2*gamma,P(Z0,v)),(-omega,P(w,v)),(-12,unit))
        eq((alpha,P(N,v)),(alpha,P(Nz(j),v)),(gamma,P(Z0,v)),(gamma,P(Zz(j),v)),(alpha,F(M(i),i,v)),(-9,unit))
        parts=[]
        for t,z in enumerate(pack(i)):
            u=Q(41,168) if t%2 else Q(1,3)
            parts.extend([(u,proj(z,v)),(u,S(z,y))])
        eq(*parts,(Q(16,9)*gamma,P(Z0,v)),(Q(2,3)*omega,P(w,v)),(-12,unit))
    # Annihilator on the union of both supports; check by cancellation at each q source.
    coeff=Counter()
    for j,k,l in permutations(notin(i)):
        for f0,g0,c,parts,mul in [(j,k,i,[(i,j),(k,l)],1),(i,j,k,[(j,k),(k,l)],1),(j,i,k,[(k,k),(j,l)],2)]:
            for a0,b0 in parts:
                yy=word(0,0,0,a0,b0)
                for cc,v in sp[N]|sp[Pr]:
                    if cc==-1 and v==yy:tag=('S',v)
                    elif cc==-2 and word(*v,c)==yy:tag=('P',v)
                    elif cc==c and word(*v,c)==yy:
                        assert v in {word(0,0,0,b)for b in notin(i)}
                        continue
                    else:continue
                    coeff[tag,f0]+=mul
                    coeff[tag,g0]-=mul
    assert coeff and not any(coeff.values())
print('PASS h,Q,N,Z,P*,W, six-row sum and all-input q residual identities')
for i,t,j,k in permutations(I):
    X=(K[i],t);Y0=B(t);P0=Pz(i)
    req={(-2,V(i,j)),(-2,V(i,k))}
    assert {z for z in {(K[b],a0)for b,a0 in product(I,I)} if req<=sp[z]}=={X,Y0}
    assert req<=sp[Qb(t)] # no exclusion on Q_t
    assert req|{(-1,skip(i))}=={(c,v)for c,v in sp[Y0]&sp[P0]if c<0}
    assert req|{(-1,skip(i)),(-2,U[i])}=={(c,v)for c,v in (sp[X]|sp[Y0])&sp[P0]if c<0}
    assert not any(c>=0 and v.count(0)>=3 for c,v in sp[X]|sp[Y0])
    assert not any(req<=sp[z]for z in [h(t),Nz(t),Pz(t),Zz(t),*(R(t,a0)for a0 in notin(t))])
    assert not any(req<=sp[z]for z in fm|ord54|us)
    assert not any(req<=sp[z]for wc in cand if wc!=word(0,0,0,0,*notin(i))for z in groups[wc])
    for v in (V(i,j),V(i,k)):
        eq(*[(gm,P((K[l],t),v))for l in I],(-1,unit))
        for l in notin(i):
            assert not P((K[i],l),V(i,l))
            eq((beta,F(R(i,l),j,V(i,j))),(-alpha,F(M(i),i,V(i,j))))
print('PASS both active positions, all 24 orderings, X/Y, Q caveat, R and K sums, exclusions from ordinary and graph rows')
