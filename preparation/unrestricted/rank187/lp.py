"""Finite equalities for additional Lp controls. Same exact face, no terminal table."""
from pathlib import Path
import runpy, os, sys, platform
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here.parent/'common'/'rows.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
alpha,beta,gm,omega=Q(123,112),Q(69,56),Q(41,336),Q(15,112)
N=lambda i:(K[i],0)
def y(i):return skip(i)
def v(i):return {V(i,j)for j in notin(i)}
def tags(z,c):return {s for t,s in sp[z]if t==c}
def x(i,j):return F(M(i),i,V(i,j))
eq(*((alpha,item) for i in I for item in [S(N(i),skip(i)),P(N(i),U[i]),*(P(N(i),q)for q in v(i))]),(-50,unit))
print('PASS total budget 50')
for i in I:
    w=(W[i],0)
    assert w in pure and tags(w,-2)=={U[i]}|v(i) and tags(w,-1)=={skip(i)}
    eq((alpha,P(N(i),U[i])),(beta,P(Qb(i),U[i])),(-beta,P((K[i]+1,0),U[i])),
       (-omega,S(w,skip(i))),*((-omega,P(w,u))for u in v(i)),(-Q(13,2),unit))
print('PASS all individual U bounds')
for r,t,j,k in permutations(I):
    pq={V(r,j),V(r,k)}
    for row in (B(r),B(j),B(k)):
        assert not pq<=tags(row,-2)
        assert not any(tags(row,c)&shared for c in A)
    assert sp[B(t)]&sp[h(r)]=={(-1,skip(r)),(-2,V(r,j)),(-2,V(r,k))}
    assert tags(h(r),-1)=={skip(r)}
    assert word(r,*V(r,j))!=skip(r)
    for i,b in [(r,t),(t,r),(j,r),(k,r)]:
        rb=R(i,b)
        hit=set.intersection(sp[N(i)],*(sp[R(i,z)] for z in notin(i)))
        assert {(c,s) for c,s in hit if c<0}=={(-1,skip(i)),(-2,U[i])}|{(-2,w)for w in v(i)}
        assert tags(rb,i)=={U[i]}
        eq((beta,F(rb,i,U[i])),(-2,unit))
        eq((beta,P(rb,V(i,b))),(-beta,P(Qb(i),V(i,b))))
        eq((beta,S(rb,skip(i))),(-beta,S(Qb(i),skip(i))),(-alpha,S(B(b),skip(i))))
        eq((beta,P(Qb(i),U[i])),(-2,unit),(-beta,S(rb,sub(b,i))),(-beta,P(rb,U[i])),
           *((beta*Q(15,46),P((K[i]+2,b),a(b,u)))for u in notin(i,b)),
           *((-beta*Q(5,46),P((W[i],b),a(b,u)))for u in notin(i,b)))
        eq((beta,S(h(i),skip(i))),(beta,S(Qb(i),skip(i))),(-9,unit))
        if i!=r:
            for z in notin(i):
                assert not pq<=tags(R(i,z),-2)
        for z in notin(i):
            for c in notin(i):
                terms={(f0,v0)for f0,v0 in hit if f0==-1 and v0==skip(i) or f0 in (c,-2) and word(c,*v0)==skip(i)}
                assert terms=={(-1,skip(i)),(-2,V(i,c)),(c,V(i,c))}
                eq((beta,F(R(i,z),c,V(i,c))),(-alpha,x(i,c)))
                eq((alpha,F(N(i),c,V(i,c))),(-alpha,x(i,c)))
    for i in I:
        eq(*((beta,P(h(u),V(u,i)))for u in notin(i)),*((beta,P(Qb(u),V(u,i)))for u in notin(i)),
           *((alpha,x(i,u))for u in notin(i)),(-alpha,mass(K[i])),(9,unit))
print('PASS 24 permutations, reciprocal slack, D support intersections, observed events, incoming columns conditional on k')
# Direct proof at the seventh stop.
import json
first=json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
capacity={s:set(Y) for s in range(179)}
for y,row0 in zip(Y,first,strict=True):
    for c in A:
        law=Counter({int(k):Q(vv)for k,vv in row0['next_skip'].items()})
        law.update({int(k):Q(vv)for k,vv in row0['next_read'][c].items()})
        w=y+(c,)
        laws=[Counter(combinations(word(*w,b),5))for b in A]
        upper=laws[0]
        for q in laws[1:]:upper &= q
        assert sum(upper.values())==6+int(len(set(w))==5)
        for s in law:capacity[s].intersection_update(upper)
        if w==(0,1,2,3,4,0):key=law; fixed=upper
for i in I:
    assert key[K[i]]==gm and {s for s in key if skip(i)in capacity[s]}=={K[i]}
    assert capacity[K[i]]=={skip(i)} and fixed[skip(i)]==1
    assert 56*Q(1,21)/key[K[i]]==Q(896,41)
print('PASS 630 histories, all four k(K_i)=896/41 by the seventh stop')
assert Q(4)+4+Q(5,2)+2==Q(25,2)
assert 50+8-2*(Q(13,2)-2)==49
assert Q(25,2)/49==Q(25,98)>Q(8,33)>Q(25,107)>Q(2,9)
print('PASS 25/98 > 8/33 > 25/107 > 2/9')
