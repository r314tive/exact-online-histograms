"""Exact certificates, standard library only."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).resolve().parents[1]/'upper.py')).items()if not k.startswith('_')})
# A single extra fixed response X, uniform at input zero and U_0 elsewhere.
X0=Counter({(0,U[j]):D(1,4)for j in I})
X0.update({(c,U[0]):1 for c in I})
assert mass(X0)==1
K0=L[167]
assert K0==Counter({(c,U[0 if c else 1]):1 for c in A})
Z=combine((1,X0),(-1,K0))
Tnew=combine((D(3,2),L[166]),(-D(1,2),K0))
assert mass(Tnew)==1
ref={s:L[s]for s in range(171)}
ref[166]=Tnew
ref[191]=X0
def migrate(w):
    # Old row 166 is two-thirds Tnew plus one-third K0.
    return combine((1,w),(D(w.get(166,0),3),{166:-1,167:1}))
def sumrows(w,labels=ref):
    return combine(*((x,labels[i])for i,x in w.items()))
def adjust():
    tr={ab:migrate(row)for ab,row in tx.items()}
    for ab,row in tr.items():
        if row!=tx[ab]:assert sumrows(row)==sumrows(tx[ab],L)
    # delta_i is the variation of E_i in coefficient space.
    sw={1:1,2:3,3:4,4:3}
    delta={i:combine((D(2,3),{166+sw[i]:1}),(-D(2,3),{167:1}))for i in I}
    delta[0]={}
    z={191:1,167:-1}
    B={i:combine((2,z),(-3,delta[i]))for i in I}
    for i in I:
        for ab,change in [((75,i),delta[i]),((K[i],i),combine((1/alpha,B[i]))),
                          ((132+2*i,-1),combine((-D(2,3),delta[i]))),
                          *[((132+2*i,j),combine((D(2,3),delta[i]),(-D(2,3),delta[j])))for j in A]]:
            tr[ab]=combine((1,tr[ab]),(1,change))
            assert min(tr[ab].values())>0 and sum(tr[ab].values())==sum(tx[ab].values()),ab
    return tr,{i:sumrows(B[i])for i in I}
trans,changes=adjust()
def verify_changes():
    delta={}
    for ab,row in trans.items():
        if any(s>=171 and s!=191 for s in row):continue
        dr=combine((1,sumrows(row)),(-1,sumrows(tx[ab],L)))
        if dr:delta[ab]=dr
    print('Ordinary branches changed',len(delta))
    for i in I:
        z={(0,U[i]):2*Z[0,U[i]]}
        delta[M(i)]=combine((-1/alpha,z))
        delta[N(i)]=combine((1/alpha,z))
        for c in I:delta[K[i]+1,c]=combine((1/beta,z),(-int(c==i)/beta,changes[i]))
        mm,qq=baseline(i,False,1)
        after=combine((1,qq),(-1,changes[i]))
        assert {k:v for k,v in after.items()if v<0}=={(c,U[i]):-D(1,2)for c in [0,i]},(i,after)
    for (b,z,dist)in groups:
        d=combine(*((m,delta[s,a])for s,m in dist for a in [-1,b]if (s,a)in delta))
        assert not d,(b,z,d)
    print('PASS all U corrections cancel on 1070 groups. Q deficits are exactly 1/2 at (0,i) and (i,i).')
verify_changes()
def construct(y,q,H):
    labels=ref.copy()
    tr={ab:x.copy()for ab,x in trans.items()}
    for i in I:
        m,a=core(i,y,True)
        m0,b0=baseline(i,False,q)
        b0=combine((1,b0),(-1,changes[i]))
        labels[k(i)]=normalized(combine((1,m0),(1,m)))
        for j in [1,2]:labels[k(i)+j]=split(k(i)+j,0,q)
        last=k(i)+4
        if i not in H:
            labels[last]=normalized(a)
            labels[last-1]=normalized(combine((1,b0),(1,a)))
            continue
        chunk=H[i]
        labels[191+i]=normalized(chunk)
        labels[last]=normalized(combine((1,a),(-1,chunk)))
        labels[last-1]=normalized(combine((1,b0),(1,chunk)))
        for row in tr.values():
            if last in row:
                row[191+i]=row[last]/10
                row[last]*=D(9,10)
        tr[Q(i)][last]=D(9,2)/beta
        tr[Q(i)][last-1]-=tr[Q(i)][last]
    valid(labels,tr)
    return labels,tr
def assess(samples,price):
    H=takeout(samples,True)
    transitions=None
    allq=[]
    for q in I:
        qq=[]
        for y in samples:
            labels,path=construct(y,q,H)
            if transitions is None:transitions=path
            assert transitions==path
            check(labels,path,pvec(y),q)
            qq.append(labels)
        assert moves(qq)==price
        allq.extend(qq)
    assert moves(allq)==price+8
    for i in labels:
        union=set().union(*(o[i]for o in allq))
        assert not any(all((c,v)in union for c in A) for v in set(y for c,y in union if c>=0))
    print('PASS width',len(labels),'fixed q',price,'variable q',price+8,'shared',sorted(H),'profiles',len(allq),flush=True)
if __name__=='__main__':
    assess([edge(0,0),edge(D(3,4),D(3,4))],8)
    assess([stars({i:D(1,16)+D(3,4)*int(i==j) for i in I})for j in I],8)
    assess([stars({i:D(i==j)for i in I})for j in I],12)
