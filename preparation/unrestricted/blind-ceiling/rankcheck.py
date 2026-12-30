"""Finite side of six independent lifts and the entry tests for the root projection."""
from pathlib import Path
src=(Path(__file__).parent/'read.py').read_text().split("if __name__")[0]
exec(src)
def g(i):return [119,129,132,141][i-1],-1
for i in I:
    assert h(i)in all854 and Zx(i)in all854
    for z in [h(i),Zx(i),B(i),H]:assert not (foot(z)-shared)
    assert sp[Zx(i)]=={(-2,v)for v in star(i)}|{(-1,skip(i)),(-2,U[i])}
    assert sp[h(i)]==sp[Zx(i)]
    eq((gamma,P(Zx(i),U[i])),(-beta,P(Qb(i),U[i])),(-omega,P(Wx(i),U[i])),(beta,P(Px(i),U[i])))
    eq((alpha,S(Nx(i),skip(i))),(gamma,S(Zx(i),skip(i))),(-9,unit))
    eq((alpha,S(Nx(i),skip(i))),(beta,P(Px(i),U[i])),(omega,S(Wx(i),skip(i))),
       *((omega,P(Wx(i),v))for v in star(i)),*((-gamma,P(Zx(i),v))for v in star(i)),
       (-beta,P(Qb(i),U[i])),(6,unit))
    for j in I:
        if j==i:continue
        for s in I:assert not(foot((K[s],j))&edges(i))
        for z in [(K[j],i),(K[j]+2,i)]:
            assert z in all854 and not (foot(z)-shared-edges(i))
            assert proj(z,n(i,j))==lin((-1,S(z,sub(i,j))))
            assert all(not proj(z,n(i,l))for l in notin(i,j))
        for v in edges(i):
            eq(*((1,C(i,j,v))for j in notin(i)),(-1,unit))
    for y in cand:
        loc=edges(i)&set(combinations(y,4))
        if len(loc)>1 and any(0 in v for v in loc):
            assert not((X30-edges(i))&set(combinations(y,4)))
        if shared&set(combinations(y,4)):
            assert all(not skipmat[y][sub(i,j)]for j in notin(i))
    assert not shared0(g(i))
    assert all(v in U.values()and v!=U[c]for c,v in sp[g(i)]if c>=0)
    eq((1,S(g(i),A)),(-8,unit))
    for c in set(A)-{i}:
        for j in set(A)-{c}:
            eq((1,F(g(i),c,U[j])),(-2 if j==i else -Q(22,9),unit))
print("PASS 4 roots, 12 ordered pairs, 251 graph supports, g_i off-diagonal rows.")
