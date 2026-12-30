"""Equalities and support checks for the sharp endpoint. No table is used."""
import os,platform,sys,runpy
from pathlib import Path
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
wd=Path(__file__).resolve().parent
globals().update({k:v for k,v in runpy.run_path(str(wd.parent/'common'/'rows.py')).items() if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
N=lambda i:(K[i],0)
P0=lambda i:(K[i]+1,0)
def pack(i):return [(s,0)for w in sorted(notin(i))for s,c in Z(w,i)]
def Du(i,z,v):return lin((Q(1,3),proj(z,v)),(Q(1,3),S(z,skip(i))))
def dual_check(i):
    # On N and P* the only terms are S or a prep/free contribution
    # with old part T_j. With input-independent old parts the sum vanishes.
    T={word(0,0,0,v)for v in notin(i)}
    sr=set()
    for j,k,l in permutations(notin(i)):
        for f,g,c,keys,d in [(j,k,i,[(i,j),(k,l)],1),(i,j,k,[(j,k),(k,l)],1),(j,i,k,[(k,k),(j,l)],2)]:
            for a0,b0 in keys:
                hh=word(0,0,0,a0,b0)
                for key in sp[N(i)]|sp[P0(i)]:
                    a1,v=key
                    if a1==-1 and v==hh:
                        q=key
                    elif a1 in (-2,c) and word(c,*v)==hh:
                        assert v in T
                        q=(-2,v)
                    else:continue
                    sr.add((q,hh,c,f,g,d))
    cnt=Counter()
    for j,k,l in permutations(notin(i)):
        for f,g,c,keys,d in [(j,k,i,[(i,j),(k,l)],1),(i,j,k,[(j,k),(k,l)],1),(j,i,k,[(k,k),(j,l)],2)]:
            for a0,b0 in keys:
                hh=word(0,0,0,a0,b0)
                for q in {q for q,out,x,a,b,d0 in sr if out==hh and x==c}:
                    cnt[q,f]+=d
                    cnt[q,g]-=d
    assert cnt and not any(cnt.values()),cnt
for i in I:
    dual_check(i)
    for j in notin(i):
        T=word(0,0,0,j)
        for c in A:
            eq((beta,F(P0(i),c,T)),(alpha,F(N(i),c,T)),(-beta,F(P0(i),i,T)),(-alpha,F(N(i),i,T)))
    assert not any(c>=0 and t.count(0)>=3 for b in I for c,t in sp[B(b)])
    print('pack',i,pack(i))
    star={V(i,j)for j in notin(i)}
    aux=(K[i]+2,0);extra=[(K[i]+x,0)for x in (3,4,5)];w=(W[i],0)
    for z in [aux,w,*extra,*pack(i)]:
        assert z in pure and foot(z)&shared<=star,(z,support(z))
        if z not in pack(i):
            assert sp[z]<={(-2,v)for v in star|{U[i]}}|{(-1,skip(i))},(z,support(z))
        else:
            assert (-1,skip(i))in sp[z]
    for v in star|{skip(i)}:
        f=S if v==skip(i)else P
        eq((4,f(aux,v)),*((-1,f(z,v))for z in [w,*extra]))
    for z,scale,num in [(aux,gamma,Q(45,2)),(w,omega,Q(15,2))]:
        eq(*[(scale,(P if c==-2 else S)(z,v))for c,v in sp[z]],(-num,unit))
    eq((alpha,S(N(i),skip(i))),(gamma,S(aux,skip(i))),(-9,unit))
    eq((alpha,P(N(i),U[i])),(gamma,P(aux,U[i])),(-14,unit))
    eq((alpha,P(N(i),U[i])),(-beta,P(h(i),U[i])),(-beta,P(P0(i),U[i])),(omega,P(w,U[i])),(-8,unit))
    eq((beta,P(Qb(i),U[i])),(beta,P(h(i),U[i])),(-6,unit))
    eq((beta,S(P0(i),skip(i))),(-beta,S(Qb(i),skip(i))),(-9,unit),(gamma,S(aux,skip(i))),(-omega,S(w,skip(i))))
    for j in notin(i):
        v=V(i,j)
        eq((beta,P(P0(i),v)),(-12,unit),(-beta,P(Qb(i),v)),(alpha,P(N(i),v)),(2*gamma,P(aux,v)),(-omega,P(w,v)))
        eq((alpha,P(N(i),v)),(alpha,P(N(j),v)),(gamma,P(aux,v)),(gamma,P((K[j]+2,0),v)),(-9,unit),(alpha,F(M(i),i,v)))
        eq(*[(Q(41,56)if t%2 else 1,Du(i,z,v))for t,z in enumerate(pack(i))],(-12,unit),(Q(16,9)*gamma,P(aux,v)),(Q(2,3)*omega,P(w,v)))
print('PASS dual annihilation and N,P*,Z,W, pack, supports for four stars and all 12 directions')
for i,j,k,t in permutations(I):
    pure0={a for a in sp[P0(i)] if a[0]<0}
    assert sp[B(t)]&pure0=={(-1,skip(i)),(-2,V(i,j)),(-2,V(i,k))},(i,t,support(B(t),sp[P0(i)]))
    assert (sp[B(t)]|sp[(K[i],t)])&pure0=={(-1,skip(i)),(-2,V(i,j)),(-2,V(i,k)),(-2,U[i])}
    assert not {(-2,V(i,j)),(-2,V(i,k))}<=sp[R(i,j)]&sp[R(i,k)]&sp[R(i,t)]&sp[(K[i],j)]
    assert not {(-2,V(i,j)),(-2,V(i,k))}<=sp[R(j,i)]
    eq((beta,P(h(i),V(i,j))),(beta,P(Qb(i),V(i,j))),(-alpha,P(M(j),V(i,j))))
print('PASS X,Y intersections and G for 24 orderings')
H=runpy.run_path(str(wd/'quadratic.py'))['H']
def signs(d,w):
    den=2-w
    c=2*d*den-(21-d)
    F=(1+3*w/8)*c-Q(27,2)*den
    G=F+2*(d*w-d+6)/3
    return F,G
w1,w2,w3=1-Q(15,2)/H,1-6/H,Q(15,2)/H
assert 0<w1<w2<w3<1
for w in (w1,w2,w3):
    f,g=signs(H,w)
    print('w, (2-w)*F, (2-w)*G',w,f,g)
    if w==w1:assert f==0
    if w==w2:assert f==g>0
    if w==w3:assert g>0
    u,v=signs(H+1,w)
    assert u>f and v>g
print('PASS sharp endpoint signs, 22H^2-161H-450 = 0')
