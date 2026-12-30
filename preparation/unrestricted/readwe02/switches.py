"""Small independent checks on the closed finite parts of §§5–7. No dual elimination."""
from pathlib import Path
from itertools import permutations, product, combinations
from math import lcm
from fractions import Fraction as Q
import runpy, os
if not __debug__:raise SystemExit('enable assertions')
W=Path(__file__).resolve().parent
env=runpy.run_path(str(W/'audit.py'))
for k in ('I','A','K','E','U','V','Y','Z','Q','lo','word','add','fixed','mul','sub','base','read','Lrows','mix','checked','put','profile','singleton','c','select','DIR'):globals()[k]=env[k]
def transport():
    mu={}
    for y,r in zip(Y,base['layers'][0],strict=True):
        for j,t in zip(A,r['next_read'],strict=True):
            mu[y,j]={s:Q(r['next_skip'].get(str(s),0))+Q(t.get(str(s),0))for s in map(int,set(r['next_skip'])|set(t))}
    assert len(mu)==630
    sig={tuple(r.get(s,0)for r in mu.values()):s for s in range(179)}
    assert len(sig)==179
    action={}
    for g in permutations(I):
        p=dict(zip(A,('0',*g)))
        cols=[mu[word(*(p[l]for l in y)),p[a]] for y,a in mu]
        fwd=[None]*179
        for j in range(179):
            pre=sig[tuple(r.get(j,0)for r in cols)]
            fwd[pre]=j
        assert set(fwd)==set(range(179))
        action[g]=fwd
        for (y,a),col in zip(mu,cols):
            assert col=={fwd[j]:v for j,v in mu[y,a].items()}
    assert len(action)==24
    for g,h in product(action,repeat=2):
        gh=tuple(g[int(i)-1]for i in h)
        assert action[gh]==[action[g][k]for k in action[h]]
    print('PASS 24 permutations of 630 laws, 179 distinct signatures, all 576 products')
def check(doc,axes,pure=False):
    D=lcm(2016,*(Q(t).denominator for layer in doc['layers']for r in layer for k,v in r.items()for m in ([v]if 'skip'in k else v)for t in m.values()),*(Q(t).denominator for _,_,_,_,*ss in axes for t in ss))
    (_,_,last),(_,T1,_),*_rest=Lrows(doc,axes,D)
    rows={a:mix(last,t)for a,t in T1.items()}
    def co(key,tag,v):
        return mul(rows[key].get((tag,v),Z),56)
    def S(key,y):return co(key,'*',word(y))
    def P(key,t):return co(key,'-',word(t))
    def delta(key,t):
        out=mul(P(key,t),3)
        for a in A:
            out=sub(out,mul(S(key,t+a),t.count(a)+1))
        return out
    def B(i):return (K[i],i)
    def M(i):return (K[i],'*')
    def Qb(i):return (K[i]+1,i)
    def R(i,l):return (K[i]+1,l)
    def d(i,j):return word('00'+i+j)
    big=select(base,env['g']['rowdoc'](DIR/'one186.json'))
    assert len(big)==854
    if pure:
        used=set(j for k in big for j in T1[k])
        assert used==set(range(148))
    for i in I:
        assert sum(t[0]for t in T1[M(i)].values())*41==D*16
    for i,l,j,k in permutations(I):
        out=c(672*D*D)
        for factor,term in ((276,P(R(i,l),d(j,k))),(246,P(B(l),d(i,l))),(276,P(Qb(i),U[i])),(369,P(M(l),d(j,k)))):
            out=add(out,mul(term,factor))
        for t,v in ((j,k),(k,j)):
            z=d(l,t)
            Dilt=sub(mul(P(R(i,l),z),3),mul(S(R(i,l),'00'+l+l+t),2))
            assert Dilt==add(delta(R(i,l),z),S(R(i,l),'0'+U[i]))
            out=add(out,mul(Dilt,230))
            for a,r,y in ((138,(K[i]+1,'*'),z),(123,(K[i],l),z),(-82,(K[v],l),z),(328,(K[v],l),d(i,t))):
                assert r in big
                zz=delta(r,y)
                if pure and {i,l} in ({'1','2'},{'3','4'}):assert zz==Z
                out=add(out,mul(zz,a))
        assert out==Z
    print('PASS 24 unspecialized 188+eta identities at required k, zero corrections on 148 witness'if pure else 'PASS 24 affine 188+eta identities at required k')
if __name__=='__main__':
    transport()
    check(read(W.parent/'pure-review'/'machine-pure148-total271.json'),[],True)
    for n in ('one186','staticStar185','staticPath185','static187'):
        check(read(DIR/(n+'.json')),read(DIR/(n+'-axes.json')))
