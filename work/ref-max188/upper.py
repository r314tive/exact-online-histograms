"""Rebuild the affine face with refute180/audit.py 1-224.
Use independent restrictions of its full integer equations to test the
linear claims required for the diameter argument at arbitrary fixed centre.
No import from the original diameter analyses.
"""
from pathlib import Path
import time,os
from hashlib import sha256
assert __debug__ and os.nice(0)>=15
path=Path(__file__).resolve().parents[1]/'refute180/audit.py'
prefix=''.join(path.read_text().splitlines(keepends=True)[:224])
print('script',sha256(Path(__file__).read_bytes()).hexdigest())
print('audit prefix',sha256(prefix.encode()).hexdigest())
assert prefix.count('del eqs')==1
env={'__file__':str(path),'__name__':'audit_prefix'}
exec(compile(prefix.replace('del eqs','system=eqs'),str(path),'exec'),env)
globals().update({k:v for k,v in env.items()if not k.startswith('__')})
alpha,beta=Q(123,112),Q(138,112)
def scaled(a0,v):return combine((a0,v))
def summ(*parts):return combine(*((1,v)for v in parts))
def subtract(a,b):return combine((1,a),(-1,b))
def M(i):return K[i],-1
def N(i):return K[i],0
def R(i,j):return K[i]+1,j
def L(i):return R(i,-1)
def G(i):return R(i,0)
def target(i,j):return w(0,*V(i,j))
def tau(j):return w(0,0,0,j)
def other(i):return tuple(j for j in I if j!=i)
def inj(i,j):
    v=V(i,j)
    return subtract(scaled(alpha,P(N(i),v)),scaled(beta,summ(P(R(i,j),v),P(L(i),v))))
def vol(i):return summ(scaled(2,one),scaled(alpha,summ(S(N(i),q[i]),P(N(i),U[i]),*(P(N(i),V(i,j))for j in other(i)))))
def full(z,c,v):return summ(P(z,v),F(z,c,v))
def obs(z,c,y):
    if c not in y:return S(z,y)
    v=list(y);v.remove(c)
    return summ(S(z,y),full(z,c,tuple(v)))
def install(v,relative=False):
    rem=reduce(v)
    if not rem:return
    j=max(k for k in rem if k>=0)
    order[j]=len(basis)
    basis[j]=rem
for i in I:
    # Forced seventh skip from lines 78-82 of the refute180 reconstruction.
    install({K[i]:41,-1:-896})
volsum=summ(*(vol(i)for i in I))
eq((1,volsum),(-58,one))
for i in I:
    eq((beta,{K[i]+1:1}),(-24,one))
    assert 56*alpha-24==Q(75,2) and 56*beta-24==45
    for j in other(i):
        eq((alpha,S(N(i),target(i,j))),(beta,S(G(i),target(i,j))),(-9,one))
        for c in A:
            eq((alpha,full(N(i),c,tau(j))),(beta,full(G(i),c,tau(j))),(-6,one))
    for c in A:
        raw=summ(F(G(i),c,U[i]),*(summ(S(G(i),target(i,j)),full(G(i),c,tau(j)))for j in other(i)))
        eq((beta,raw),(-1,vol(i)),(-Q(19,2),one))
    assert coord(L(i),-1)=={q[i]} and all(not coord(L(i),c)for c in A)
    assert all(coord(G(i),j)=={U[i],tau(j)} and U[i] not in coord(N(i),j)for j in other(i))
    assert all(coord(R(i,j),i)=={U[i]}for j in other(i))
print('PASS integer identities, 58, 24, 9, 6, 19/2; selected supports')
special={r for s in K.values() for r in (s,s+1)}
outside=[dict(mu) for z,mu in past if set(dict(mu)).isdisjoint(K.values())]
assert set().union(*outside)==set(range(179))-special
def mu(wrd):
    x=tuple(map(int,wrd))
    key=mu0[Y.index(w(*x[:5]))]
    m=Counter()
    for row in [key['next_skip'],key['next_read'][x[-1]]]:
        for j,t in row.items():m[int(j)]+=Q(t)*672
    return +m
assert sum(set(mu(''.join(map(str,(*x,c))))).isdisjoint(K.values()) for x,c in product(Y,A))==561
signed=Counter()
for i,word in zip(I,['002344','001344','001244','001233']):
    z=mu(word)
    assert {s:z[s]for s in special if z[s]}=={K[i]:82,K[i]+1:92}
    signed.update(z)
signed.update(mu('012344'));signed.subtract(mu('001234'))
assert min(signed.values())>=0 and all(signed[K[i]]==0 and signed[K[i]+1]==92 for i in I)
active={ab for ab in by if ab[0]in special and (ab[0]not in K.values() or ab[1]<=0)}
assert len(active)==32
for ab in set(by)-active:
    assert all(coord(ab,c).isdisjoint(T|D)for c in A)
print('PASS 561 unrelated pasts, 82:92 on special states, signed combination, 32 moving branches')
for centre in I:
    # Actual homogeneous variation, with all off-branch variables held fixed.
    # No reduction of the full affine basis is needed here.
    moving=active-{L(i)for i in other(centre)}
    freecols={idx[*ab,c,v]for ab in moving for c,v in by[ab]}
    def restricted(r):return {j:a for j,a in r.items()if j in freecols}
    basis.clear();order.clear()
    rows=[restricted(r) for r in system]
    for v in sorted(rows,key=len):
        if v:install(v)
    checks=0
    def nil(x):
        global checks
        eq((1,restricted(x)));checks+=1
    for i in I:
        nil(F(G(i),0,U[i]))
        for j in other(i):
            nil(F(R(i,j),0,U[i]))
            nil(summ(inj(i,j),inj(j,i)))
        if i!=centre:
            nil(summ(vol(i),*(inj(j,i)for j in other(i))))
            for j in other(i):
                nil(subtract(scaled(beta,P(G(i),V(i,j))),inj(j,i)))
        for c,y in product(A,Y):
            lhs=summ(scaled(alpha,obs(M(i),c,y)),scaled(beta,obs(L(i),c,y)))
            rhs=scaled(beta,obs(G(i),c,y))
            nn=scaled(alpha,obs(N(i),c,y))
            nil(summ(lhs,rhs,nn))
            for j in I:nil(summ(lhs,scaled(beta,obs(R(i,j),c,y))))
            if i==centre:continue
            Rvec=summ(*(inj(j,i)for j in other(i) if w(c,*V(i,j))==y),
                      *(scaled(beta,S(G(i),target(i,j)))for j in other(i)if target(i,j)==y),
                      *(scaled(beta,full(G(i),c,tau(j)))for j in other(i)if w(c,*tau(j))==y),
                      scaled(beta,F(G(i),c,U[i])) if y==w(c,*U[i])else {})
            nil(subtract(Rvec,rhs))
            nil(subtract(summ(Rvec,nn),scaled(beta,obs(R(i,centre),c,y))))
    print('PASS centre',centre,'dimension',len(freecols)-len(basis),'linear queries',checks,flush=True)
d0=Q(21,2);n0=Q(49,6);z=Q(10,21);w0=Q(35,3)
assert 58-w0-n0-3*d0==14*z
B=58-w0-n0-Q(1,2)-2*(d0+1)
assert B==Q(44,3)
massmax=B+Q(19,2)
assert massmax==Q(145,6)
diam=1-1/massmax
assert diam==Q(139,145)
assert 42/n0**2<Q(5,7)
dcentre=Q(50,3)+(1+21/n0)*(2*n0/7-2)
assert dcentre==Q(125,7)
limits=[Q(50,53),dcentre/24+Q(3,14),Q(5,6),5/d0,(4+5*z)/7,2/w0+Q(2,7),z/n0+Q(2,7),(2+(1+18/n0)*z)/6+Q(2,7)]
assert max(limits)==Q(23,24)<diam
print('PASS arithmetic',diam,'other classes',*map(str,limits),'CPU seconds',time.process_time())
