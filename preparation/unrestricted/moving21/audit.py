"""Finite coefficient audit of the REAL intervals, independent of generator and LP.
Inputs are the six rational anchor tables only. Re-run independent.py to establish
the sampling and preparation targets on the anchors themselves.
"""
import os,platform,sys,gzip,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations,combinations_with_replacement
assert __debug__
wd=Path(__file__).resolve().parent
A=tuple(range(5))
Y=list(combinations_with_replacement(A,5));index={y:i for i,y in enumerate(Y)}
V=list(combinations_with_replacement(A,4))
U=lambda i:tuple(k for k in A if k!=i)
add=lambda v,c:index[tuple(sorted(v+(c,)))]
labels=range(188)
active={170,175,180,185,186}
E={167,172,177,182}
pm={166,169,170,171,173,174,175,176,179,180,181,184,185,186}
qm={167,168,172,173,177,178,182,183}
def get(file):
    raw=gzip.decompress((wd/(file+'.json.gz')).read_bytes())
    print('input',file,hashlib.sha256(raw).hexdigest())
    return json.loads(raw)
def rows(data,prefix=''):
    yield -1,data[prefix+'skip']
    yield from enumerate(data[prefix+'read'])
def transition(obj):
    m=obj[0]['layers'][1]
    result=[Counter()for _ in labels]
    for s,r in enumerate(m):
        for c,x in rows(r,'next_'):
            for l,b in x.items():result[int(l)][s,c]=F(b)
    return result
def laws(obj):
    a=[Counter({(c,int(y),0):F(x)for c,b in rows(row)for y,x in b.items()})for row in obj[0]['layers'][2]]
    for t,l,c,y,*v in obj[1]:
        assert t==1 and len(v)==8
        for k,r in enumerate(v,1):
            if F(r):a[l][c,y,k]=F(r)
    return a
def scaled(a,k):return Counter({j:x*k for j,x in a.items()if x*k})
def lin(*pairs):
    out=Counter()
    for c,v in pairs:
        for i,k in v.items():out[i]+=c*k
    return Counter({j:x for j,x in out.items()if x})
def obs(a,g):
    return {(c,y,i):a[-1,y,i]+a[c,y,i]for c in A for i in range(1+4*g,5+4*g) for y in {y for b,y,_ in a if b in (-1,c)}
            if a[-1,y,i]+a[c,y,i]}
def slope(a,g):
    ys={y for c,y,k in a}
    return max(F(sum(abs(a.get((c,y,i),0)-a.get((c,y,j),0))for y in ys),2)
               for c in A for i,j in combinations(range(1+4*g,5+4*g),2))
def witness(obs0):
    return next((k for k,x in obs0[0].items()if all(x*d.get(k,0)>0 for d in obs0)),None)
def floor(a,c,y):
    return a[c,y,0]+min(a[c,y,i]for i in range(1,5))+min(a[c,y,i]for i in range(5,9))
def room(a,unit):
    if len(unit)==5:return floor(a,-1,index[unit])
    return min(floor(a,c,add(unit,c))for c in A)
def samewinner(all_laws):
    for v in V:
        sh=set(A)
        for a in all_laws:
            vec={c:tuple(a[c,add(v,c),k]for k in range(9))for c in A}
            cand=min(vec.values(),key=lambda x:x[0])
            assert all((u[0]-cand[0]+min(u[j]-cand[j]for j in range(1,5))+
                        min(u[j]-cand[j]for j in range(5,9)))>=0 for u in vec.values())
            sh &= {c for c,u in vec.items()if u==cand}
        assert sh,v
def audit():
    # Coordinates are (a,T,delta). The only varying corner weights are a and 75/2-a.
    anchors=[(k+'-'+str(i),a,t,F(i,8))for k,a,t in [('A',F(12),F(0)),('B',F(13),F(0)),('C',F(131,10),F(1,5))]for i in [0,1]]
    data=[get(s)for s,*_ in anchors]
    first=data[0][0]['layers']
    for doc,ax in data:
        assert doc['layers'][0]==first[0]
        assert all(list(rows(x))==list(rows(y))for x,y in zip(doc['layers'][1],first[1],strict=True))
    tr=[transition(obj)for obj in data]
    L=[laws(obj)for obj in data]
    M=[{170:F(12),167:F(51,2),175:F(33,4),172:F(97,4),186:F(5),180:a,185:a,177:F(75,2)-a,182:F(75,2)-a}for s,a,t,z in anchors]
    W=[[scaled(v,m.get(l,1))for l,v in enumerate(r)]for m,r in zip(M,L,strict=True)]
    varying=set()
    for l in labels:
        if any(la[l]!=L[0][l]for la in L[1:])or l in active|E:
            varying.add(l)
            assert all(scaled(ts[l],M[0].get(l,1))==scaled(tr[0][l],ms.get(l,1))for ts,ms in zip(tr,M,strict=True)),l
            samewinner([a[l]for a in W])
        else:samewinner([W[0][l]])
    assert varying<=set(range(166,187))
    print('PASS simultaneous minima on 13160 slots, proportional columns on all varying labels',sorted(varying),flush=True)
    # Check every pure part used in the transfers, every donor and receiver occurrence, and all reserves.
    units={29:(0,*U(1)),137:U(2),135:U(3),134:U(4)}
    for l,u in units.items():
        law={(-1,index[u],0):1}if len(u)==5 else{(c,add(u,c),0):1 for c in A}
        assert all(a[l]==law for a in L)
    # Only output 01234 can be returned on every input. An input witnessing zero
    # read survives even if additional pure parts enter some of these laws.
    for l in labels:
        skip_y=index[A]
        available={c for c in A if all(la[l][c,skip_y,0]==0 for la in L)}
        if l in (172,175,186):available.discard(2)
        if l in (177,180):available.discard(3)
        if l in (182,185):available.discard(4)
        assert available,l
    print('PASS skip witnesses preserved under every pure transfer')
    for j,(tag,a,t,z)in enumerate(anchors):
        law=W[j]
        assert room(law[170],units[29])==9
        assert room(law[175],units[137])==F(13,4)+t
        assert room(law[186],units[137])==3-t
        assert room(law[172],units[137])==F(1,4)-t
        assert room(law[180],units[135])==F(47,8)
        assert room(law[185],units[134])==F(41,8)
        for i,(l,k)in enumerate(zip([170,175,180,185],[44,33,26,20]),1):
            s=M[j][l]
            expected={(k,0):s*F(2,123)}|{(k+1,h):s/69 for h in range(1,5)if h!=i}
            assert tr[j][l]==expected and tr[j][l-3]=={(k,0):M[j][l-3]*F(2,123)}
        assert tr[j][186]=={(33,0):F(10,123),(34,-1):F(5,69)}
        assert tr[j][137][34,-1]==F(3,69)
    print('PASS all pure donors, recipients and exact reserves')
    # Weighted, observable direction coefficients. A common sign witness ensures
    # that interpolation cannot cancel a moving label. Stationary rows stay fixed.
    for g,movers in [(0,pm),(1,qm)]:
        for l in labels:
            blocks=[obs(la[l],g)for la in W]
            if l not in movers:
                assert not any(blocks)
                continue
            assert witness(blocks)is not None,(g,l)
            if g:
                assert all(b==blocks[0]for b in blocks)
                val=F(3,4)if l in E else F(1,60)
                assert slope(blocks[0],g)==val
            elif l not in active:
                assert max(slope(b,g)for b in blocks)<=F(7,64)
            else:
                for h,b in enumerate(blocks):
                    name,a,t,z=anchors[h]
                    assert b==lin((1-5*t-8*z,blocks[0]),(8*z,blocks[1]),(5*t,blocks[4]))
                    U2=max(F(3,2)-t/2+z,F(3,2)+t/6+z/3)
                    val={170:F(5,2)-z,175:U2,180:F(5,2)+z,185:F(5,2)+z,186:1+t/2}[l]
                    assert slope(b,g)==val,(name,l,val,slope(b,g))
                if l==175:
                    # Fifth vertex of the two polygons: T=delta=1/8.
                    assert slope(lin((F(3,8),blocks[3]),(F(5,8),blocks[5])),g)==F(25,16)
                if l==186:
                    # At input 2 observe V_23+2 = 00124. The variation
                    # from e_3 to e_1 is exactly 1+T/2.
                    y=add((0,0,1,4),2)
                    assert all(b.get((2,y,1),0)-b.get((2,y,3),0)==1+t/2
                              for b,(_,a,t,z)in zip(blocks,anchors,strict=True))
    print('PASS affine p directions in (T,delta), both closed polygons, exact lambda event, weighted q directions and all price witnesses')
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    audit()
