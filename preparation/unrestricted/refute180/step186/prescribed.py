"""Sharp fixed-transition count for the prescribed branch laws of one186.
Independent of all search logs. Standard library and the two project validators.
"""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as Q
import sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from emit import A,I,Y,sec,unit,bary,family
def w(*v):return tuple(sorted(v))
U={i:tuple(x for x in A if x!=i)for i in A}
K=dict(zip(I,(44,33,26,20)))
tau=dict(zip(I,(2,1,1,1)))
L1=(45,-1)
Z1=dict(zip(I,((65,2),(88,1),(92,1),(94,1))))
def y(i,h):return w(i,*U[h])
def edge(i,j):return w(0,0,*(set(I)-{i,j}))
def M(i):return K[i],-1
def N(i):return K[i],0
def P0(i):return K[i]+1,0
def B(i):return K[i]+1,i
def R(i,j):return K[i]+1,j
def mix(*summands):
    z=Counter()
    for t,r in summands:
        for k,x in r.items():z[k]+=t*x
    return Counter({k:t for k,t in z.items()if t})
def total(r):
    totals={sum(t for (u,v),t in r.items()if u<0 or u==c)for c in A}
    assert len(totals)==1
    return totals.pop()
def row(z):
    r=Counter()
    for c,rr in enumerate([z['skip'],*z['read']],-1):
        for j,t in rr.items():
            v=list(Y[int(j)])
            if c>=0:v.remove(c)
            r[c,tuple(v)]+=Q(t)
    for v in {v for c,v in r if c>=0}:
        b=min(r[c,v]for c in A)
        if b:
            r[-2,v]+=b
            for c in A:r[c,v]-=b
    assert total(r)==1 and min(r.values())>=0
    return +r
def asdoc(r):
    assert min(r.values())>=0
    mass=total(r)
    sk={str(Y.index(v)):str(t/mass)for (c,v),t in r.items()if c==-1}
    rd=[Counter()for c in A]
    for (c,v),t in r.items():
        if c==-1:continue
        for d in (A if c==-2 else [c]):rd[d][str(Y.index(w(*v,d)))]+=t/mass
    z={'skip':sk,'read':[{k:str(t)for k,t in rr.items()}for rr in rd]}
    assert mix((mass,row(z)))==r
    return z
def decomp(doc):
    atom=list(map(row,doc['layers'][2]))
    tr={(i,c):{int(j):Q(t)for j,t in rr.items()}for i,z in enumerate(doc['layers'][1])for c,rr in enumerate([z['next_skip'],*z['next_read']],-1)}
    br={ab:mix(*[(56*t,atom[j])for j,t in z.items()])for ab,z in tr.items()}
    for rr in br.values():
        for v in {v for c,v in rr if c>=0}:
            assert any((c,v)not in rr for c in A)
    return atom,tr,br
def rank(rows,prime=1000003):
    assert all(prime%i for i in range(2,1001))
    dp={}
    for raw in rows:
        u={k:(x.numerator*pow(x.denominator,-1,prime))%prime for k,x in raw.items()}
        while u:
            j=min(u)
            if not u[j]:del u[j];continue
            if j not in dp:
                inv=pow(u[j],-1,prime);dp[j]={k:v*inv%prime for k,v in u.items()};break
            v=u[j]
            for k,r in dp[j].items():u[k]=(u.get(k,0)-v*r)%prime
    return len(dp)
def delta(rr,v):
    return 3*rr[-2,v]-sum((1+v.count(c))*rr[-1,w(*v,c)]for c in A)
def functional(i,rr):
    x,l=sorted(set(I)-{i,tau[i]})
    return delta(rr,w(i,i,x,l))-delta(rr,w(0,i,i,x))
def X(rr):return Counter({(c,v):t for (c,v),t in rr.items()if c>=0 or(c==-1 and v==A)})
def free(rr):return Counter({(c,v):t for (c,v),t in rr.items()if c>=0})
def lower():
    doc,ax,_=family('one186')
    atom,tr,br=decomp(doc)
    universe=set(range(153))-{49}
    assert all(not X(atom[j])and all(functional(i,atom[j])==0 for i in I)for j in universe)
    def valid(ab):
        if ab==L1 or not tr[ab] or not set(tr[ab])<=universe:return False
        for i in I:
            if br[ab][-1,y(i,0)]and any(br[ab][-1,y(i,h)]for h in set(I)-{i,tau[i]}):return False
        return True
    chosen=sorted(ab for ab in tr if valid(ab))
    assert rank([br[ab]for ab in chosen])==152
    assert set(tr[L1])<=universe
    print('PASS',len(chosen),'constant pure rows of rank 152 modulo 1000003, h1 in same space')
    for i,ab in Z1.items():
        rr=br[ab]
        assert rr[-1,y(i,0)]==6
        assert {v for (c,v)in rr if c==-1 and v!=A}=={y(i,h) for h in U[i]if h!=tau[i]}
        x,l=sorted(set(I)-{i,tau[i]})
        assert not rr[-2,w(i,i,x,l)]and not rr[-2,w(0,i,i,x)]
        assert all(not rr[-1,y(j,0)]for j in I if j!=i)
        other=ab[0]+1,ab[1]
        assert all(not br[other][-1,y(j,0)]for j in I if j!=i)
        assert not X(mix((56,rr),(41,br[other]),(-Q(224,3),br[75,-1])))
    assert not any(br[75,-1][-1,y(i,0)]for i in I)
    top=[br[22,4],br[75,-1]]+[mix((Q(3,4),br[75,i]),(Q(9,8),br[132+2*i,-1]))for i in I]
    assert rank(list(map(X,top)))==6
    print('PASS four private witnesses, four null X combinations, six independent X rows')
    expected=[(1,-1,3,-3),(1,5,-11,5)]
    fixed,fa,_=family("static187")
    for i,j in product(I,repeat=2):
        test=sec['lift'](doc,ax,unit(i),unit(j))
        _,tr2,b2=decomp(test)
        assert decomp(sec["lift"](fixed,fa,unit(i),unit(j)))[2]==b2
        assert all(b2[ab]==br[ab]for ab in chosen)
        assert not X(b2[L1])
        for k,l in combinations(I,2):
            assert b2[M(k)][k,edge(k,l)]==Q(224,123)*int(i in {k,l})
        for v,rr,t0 in zip([(0,0,2,3),(0,0,2,4)],expected,[28,14]):
            assert b2[L1][-2,v]-br[L1][-2,v]==Q(t0*rr[i-1],69)
        assert set(mix((1,b2[L1]),(-1,br[L1])))<={(-2,edge(1,j0))for j0 in I if j0!=1}
        assert sum(mix((1,b2[L1]),(-1,br[L1])).values())==0
        for ab in [*Z1.values(),*((z+1,b)for z,b in Z1.values()),(75,-1),(22,4),*((75,k)for k in I),*((132+2*k,-1)for k in I)]:
            assert b2[ab]==br[ab]
    print('PASS x_ij=p_i+p_j, exact h variation, branchwise maximal preparation and constant test rows, static187 gives identical rows at all corners')
def atvertex(h,j):
    doc,ax,_=family('one186')
    tab=sec['lift'](doc,ax,unit(h),unit(j))
    atom,tr,br=decomp(tab)
    atoms={i:atom[i]for i in range(166)}
    active=set(I)-{1}if h==1 else {h}
    whites=set(I)-active
    edges0={i:(set(I)-{i}if i==h else {h})for i in I}
    for i in I:
        for ab in [N(i),P0(i),M(i)if i in active else B(i)]:atoms[ab]=br[ab]
        atoms['r',i]=free(br[R(i,i%4+1)])
        assert total(atoms['r',i])==Q(112,69)
    for k in sorted(whites):
        for i in sorted(edges0[k]):
            if h!=1:vv=free(br[M(k)])
            else:vv=Counter({(c,edge(i,k)if c!=i else U[k]):Q(224,123)for c in A})
            assert total(vv)==Q(224,123)
            atoms['s',i,k]=vv
    assert len(atoms)==185
    index={k:i for i,k in enumerate(atoms)}
    last=list(map(asdoc,atoms.values()))
    out={}
    for ab,rr in br.items():
        if set(tr[ab])<=set(range(166)):
            out[ab]=tr[ab]
            continue
        take=Counter()
        if ab in atoms:take[ab]=1
        else:
            for i in I:
                if ab==M(i)and i in whites:
                    for m0 in edges0[i]:take['s',m0,i]=1
                elif ab==B(i)and i in active:
                    take['r',i]=Q(3,4)
                    for m0 in edges0[i]:take['s',i,m0]=Q(41,184)
                elif ab in [R(i,k)for k in I if k!=i]:take['r',i]=1
        rem=mix((1,rr),*((-t,atoms[k])for k,t in take.items()))
        assert not rem or min(rem.values())>=0
        for k in [153,154,155,156,157]:
            t=rem[2,U[0]]if k==153 else rem[0,U[k-153]]
            if t:
                take[k]+=t;rem=mix((1,rem),(-t,atoms[k]))
        for y0 in Y:
            t=rem[-1,y0]
            if t:
                k=Y.index(y0);x=t/atoms[k][-1,y0];take[k]+=x;rem=mix((1,rem),(-x,atoms[k]))
        for k in range(126,153):
            tag=next(iter(atoms[k]))
            t=rem[tag]/atoms[k][tag]
            if t:take[k]+=t;rem=mix((1,rem),(-t,atoms[k]))
        assert not rem and min(take.values())>=0,(ab,rem)
        out[ab]={index[k]:t*total(atoms[k])/56 for k,t in take.items()}
    def spell(vv):return {str(k):str(t)for k,t in vv.items()if t}
    tab['layers'][2]=last
    for i,z in enumerate(tab['layers'][1]):
        z['next_skip']=spell(out[i,-1])
        z['next_read']=[spell(out[i,c])for c in A]
    assert decomp(tab)[2]==br
    return tab
def recompress():
    for h in I:
        docs=[]
        for j in I:
            tab=atvertex(h,j)
            sec['verify'](sec['normalize'](tab),unit(h),unit(j),185)
            docs.append(tab)
        assert all(t['layers'][:2]==docs[0]['layers'][:2]for t in docs)
        varying={i for i in range(185)if any(t['layers'][2][i]!=docs[0]['layers'][2][i]for t in docs)}
        assert len(varying)==8
        sec['common'](docs,varying)
        print('PASS p=e'+str(h),'same branch laws in 185, constant transitions, all four q vertices, 8 changing labels')
if __name__=='__main__':
    lower()
    recompress()
