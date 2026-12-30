"""Finite premises for the width/price tradeoff of the prescribed uniform190 laws."""
from pathlib import Path
from fractions import Fraction as Q
import runpy,sys,platform,os,json
from itertools import product,combinations
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
ns=runpy.run_path(str(home/'uniform.py'))
pr=runpy.run_path(str(home.parent/'refute180'/'step186'/'prescribed.py'))
for name in 'N R P0 M row B mix X rank decomp y w delta'.split():globals()[name]=pr[name]
for name in 'central axes sec K V I A U unit bar beta alpha env'.split():globals()[name]=ns[name]
pairs={1:(2,3),2:(1,4),3:(4,1),4:(3,2)}
def functional(i,rr):
 p,h=pairs[i];r,=set(I)-{i,p,h}
 return delta(rr,w(i,i,h,r))-delta(rr,w(0,i,i,r))
def selected(tr,br):
  universe=set(range(157))-{49}
  def valid(ab):
    if not tr[ab] or not set(tr[ab])<=universe:return False
    for i,(p,h)in pairs.items():
        if br[ab][-1,y(i,0)]and br[ab][-1,y(i,h)]:return False
    return True
  return sorted(ab for ab in tr if valid(ab))
Z1={1:(65,2),2:(88,1),3:(73,4),4:(76,3)}
mates={1:2,2:1,3:4,4:3}
def RR(i):return R(i,mates[i])
def support(rr,c):return {v for (u,v),t in rr.items()if u==c and t}
diag=[(r,i)for i,r in enumerate((119,129,132,141),1)]
ordinary=[(22,4),(75,-1),*Z1.values(),*((z+1,b)for z,b in Z1.values()),*((75,i)for i in I),*((132+2*i,-1) for i in I)]
def separate(b):
 def disjoint(ab,cd):return any(not support(b[ab],c)&support(b[cd],c)for c in A)
 assert all(all(support(b[ab],c)<=set(U.values())-{U[c]}for c in A)for ab in ordinary)
 assert all(support(b[ab],0)=={U[0]}for ab in diag)
 assert all(support(b[ab],c)<=set(U.values())for ab in diag for c in A)
 assert rank([{j:b[ab][j,U[j]]for j in I}for ab in diag])==4
 for i in I:
    assert support(b[M(i)],i) and support(b[M(i)],i)<={V(i,j)for j in I if i!=j}
    assert support(b[RR(i)],i)=={U[i]}
    assert not b[B(i)][0,U[i]]
    assert b[RR(i)][0,U[i]]*beta==Q(1,2)
    assert b[B(i)][i,U[i]]*beta==Q(3,2)
    assert b[RR(i)][i,U[i]]*beta==2
    for ab in [M(i),RR(i),B(i)]:
       assert all(v.count(0)<3 for c,v in b[ab]if c>=0)
       assert not b[ab][0,U[0]] or ab==B(i)
    for ab in [*diag,*ordinary]:
       assert disjoint(M(i),ab) and disjoint(RR(i),ab)
       assert not b[ab][i,U[i]]or ab in diag
       assert not b[ab][mates[i],V(i,mates[i])]
    # The Q_i diagonal cannot use *diagonal* branch labels either.
    assert not b[B(i)][0,U[0]]
    assert all(not b[M(j)][i,U[i]] for j in I)
    for j in set(I)-{i}:
       assert disjoint(M(i),M(j))
       assert disjoint(RR(i),RR(j))
       assert not b[B(j)][i,U[i]]and not b[RR(j)][i,U[i]]
    for j in I:assert disjoint(M(i),RR(j))
    for j in set(I)-{i}:
       c=mates[i];v=V(i,c)
       assert not b[B(j)][c,v]and not b[RR(j)][c,v]
    assert all(not b[M(h)][mates[i],V(i,mates[i])] for h in set(I)-{mates[i]})
    assert support(b[M(mates[i])],i)&support(b[B(i)],i)=={U[mates[i]]}
 for ab,cd in combinations([*(N(i)for i in I),*(P0(i)for i in I)],2):assert disjoint(ab,cd)
 for ab in [*(N(i)for i in I),*(P0(i)for i in I)]:assert any(c>=0 and v.count(0)==3 for c,v in b[ab])
def fixed():
 atom,tr,b=decomp(central)
 choose=selected(tr,b)
 assert len(choose)==923 and rank([b[a]for a in choose])==156
 assert all(not X(atom[j]) and not any(functional(i,atom[j])for i in I)for j in set(range(157))-{49})
 assert all(not X(b[a]) and not any(functional(i,b[a])for i in I)for a in choose)
 print('PASS 923 pure rows of rank 156 in common kernel of four functionals')
 for i,ab in Z1.items():
    p,h=pairs[i];r,=set(I)-{i,p,h}
    cur=b[ab]
    assert cur[-1,y(i,0)]==6
    assert {v for c,v in cur if c==-1 and v!=A}<={y(i,x)for x in U[i]if x!=p}
    assert not cur[-2,w(i,i,h,r)]and not cur[-2,w(0,i,i,r)]
    for j,(pj,hj) in pairs.items():
       rj,=set(I)-{j,pj,hj}
       assert not cur[-2,w(j,j,hj,rj)] and not cur[-2,w(0,j,j,rj)]
       for t,v in cur:
           if t!=-1 or v==A or v==y(i,h):continue
           aa=functional(j,Counter({(t,v):1}))
           assert aa==(-1 if i==j and v==y(i,0)else 0),(i,j,v,aa)
    for a in choose:
       if b[a][-1,y(i,0)]:assert not b[a][-1,y(i,h)]
    for t in (ab,(ab[0]+1,ab[1])):
       assert not any(b[t][-1,y(j,0)]for j in I if j!=i)
    assert not X(mix((56,cur),(41,b[ab[0]+1,ab[1]]),(-Q(224,3),b[75,-1])))
 assert not any(b[75,-1][-1,y(i,0)]for i in I)
 top=[b[22,4],b[75,-1]]+[mix((Q(3,4),b[75,i]),(Q(9,8),b[132+2*i,-1]))for i in I]
 assert rank(list(map(X,top)))==6
 print('PASS four private witnesses, four kernel combinations and six independent X rows')
 separate(b)
 for a in choose+ordinary+diag:assert all(j<170 for j in tr[a])
 for p,q in product(map(unit,I),repeat=2):
    _,tr0,br=decomp(sec['lift'](central,axes,p,q))
    assert tr0==tr and all(br[z]==b[z]for z in choose+ordinary+diag)
    for i in I:
       assert support(br[M(i)],i)
       assert br[RR(i)][0,U[i]]*beta==Q(1,2)
       assert br[B(i)][i,U[i]]*beta==Q(3,2)
       assert br[RR(i)][i,U[i]]*beta==2
       for ab in [N(i),P0(i)]:assert any(c>=0 and v.count(0)==3 for c,v in br[ab])
    assert all(set(rr)<=set(b[a])for a,rr in br.items())
 print('PASS fixed 170, eight T witnesses, four M and eight R/Q; pointwise tally 190')
def dist(y,z):return sum(abs(x-v)for x,v in zip(y,z))/2
def pairtest(varyq=False,validate=False):
 points=[((Q(7,16),Q(7,16),Q(1,16),Q(1,16)),bar),
         ((Q(1,16),Q(1,16),Q(7,16),Q(7,16)),tuple(Q(t,10)for t in I)if varyq else bar)]
 cert=env['certificate'](points)
 price,_=env['check'](points,cert)
 assert price==8+8*int(varyq)
 family=[]
 for p,q in points:
    ref=sec['lift'](central,axes,p,q)
    _,_,b=decomp(ref);separate(b)
    family.append(b)
 for i,j in mates.items():
    x,y0=family
    assert alpha*x[M(j)][i,U[j]]==alpha*y0[M(j)][i,U[j]]==2
    assert sum(x[M(j)][i,v]for v in support(x[M(j)],i))!=sum(y0[M(j)][i,v]for v in support(y0[M(j)],i))
    assert {beta*b[RR(i)][j,V(i,j)]for b in family}=={Q(1,4),Q(7,4)}
    for b in family:
       assert b[B(i)][j,V(i,j)]==b[RR(i)][j,V(i,j)]
       assert b[RR(i)][i,U[i]]==2/beta and b[B(i)][i,U[i]]==Q(3,2)/beta
    remain=set.union(*[support(b[RR(i)],j)for b in family])-{V(i,j)}
    assert beta*sum(min(b[RR(i)][j,v]for b in family)for v in remain)==Q(1,4)
    if varyq:
       for ab in (N(i),P0(i)):
          assert any(c>=0 and v.count(0)==3 and x[ab][c,v]!=y0[ab][c,v]for c,v in x[ab])
 print('PASS pair q varies',varyq,'M masses, matching V entries, diagonal caps and common mass outside target')
 for g in range(5):
    H={}
    for i in I[:g]:
       H[i]=Counter({(c,U[i] if c in [0,i]else V(i,c)):Q(1,2)if c in [0,i]else (Q(1,4)if c==mates[i]else Q(1,2))for c in A})
       H[i].update({(mates[i],V(i,u)):Q(1,8)for u in env['rest'](i,mates[i])})
       assert ns['mass'](H[i])==Q(1,2)
    docs=[]
    for (p,q),b in zip(points,family,strict=True):
       labs,T=ns['make'](ns['tools']['stars'](p),q,H)
       raw=ns['encode'](labs,T)
       if validate:sec['verify'](raw,p,q,190+g)
       doc=json.loads(raw)
       assert decomp(doc)[2]==b
       docs.append(doc)
    assert docs[0]['layers'][:2]==docs[1]['layers'][:2]
    changes=sum(ns['output'](row(a))!=ns['output'](row(b))for a,b in zip(docs[0]['layers'][2],docs[1]['layers'][2],strict=True))
    assert changes==12-g+8*int(varyq)
    print('PASS width',190+g,'changes',changes,'sum',190+g+changes,'same branches',flush=True)
if __name__=='__main__':
 print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
 fixed()
 for flag in [False,True]:pairtest(flag,'--full'in sys.argv)
