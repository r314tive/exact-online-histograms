"""Exact finite premises for the slice price, equality and edit lower bounds.
Requires the project's common/rows.py and the non-symmetrized exposed face.
Run with python3 -IBS lower.py. No optimizer or cached estimates.
"""
from pathlib import Path
import os,json,runpy
from hashlib import sha256
if not __debug__:raise SystemExit('use python3 -IBS')
folder=Path(__file__).resolve().parent
globals().update({k:v for k,v in runpy.run_path(str(folder.parent/'common'/'rows.py')).items() if not k.startswith('__')})
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
alpha=Q(123,112)
beta=Q(69,56)
def pick(z,t):return S(z,t[1])if t[0]==-1 else P(z,t[1])if t[0]==-2 else F(z,*t)
def info(ab,c):return {v for a0,v in sp[ab] if a0==c}
N=lambda i:(K[i],0)
Pstar=lambda i:(K[i]+1,0)
Tparts={word(0,0,0,j)for j in I}
star=lambda i:{V(i,j)for j in notin(i)}
exc={v for i in I for v in (M(i),N(i),*[R(i,b)for b in A])}
assert len(exc)==28
corners=set(shared)
assert corners=={V(*e)for e in combinations(I,2)}
for z in sp:
    if z not in exc:
        for c in A:
            assert info(z,c)<=set(U.values())
for i in I:
    assert h(i)in pure and info(h(i),-2)==star(i)|{U[i]}
    assert info(M(i),i)==star(i)
    for c in A:
        assert info(Pstar(i),c)<=Tparts|{U[i]}
        assert info(N(i),c)&corners<=star(i)
        assert info(Qb(i),c)&Tparts==info(M(i),c)&Tparts==set()
    assert info(Pstar(i),-2)&corners==info(N(i),-2)&corners==star(i)
    assert info(N(i),i)=={U[i]}
    assert info(Qb(i),i)&corners==set()
    eq((beta,F(Qb(i),i,U[i])),(-Q(3,2),unit))
    for j in sorted(notin(i)):
        t=V(i,j)
        assert info(R(i,j),-2)&corners==star(i)
        assert info(R(i,j),i)=={U[i]}
        assert info(R(i,j),j)<=star(i)
        assert info(Qb(i),j)&info(M(j),j)=={t}
        assert {k for k in I if t in info(Qb(k),j)}=={i}
        assert {k for k in I if t in info(M(k),j)}=={j}
        assert {k for k in I if t in info(N(k),j)}=={i}
        assert {k for k in I for x0 in notin(k)if t in info(R(k,x0),j)}=={i}
        eq((alpha,P(M(i),t)),(alpha,P(M(j),t)),(alpha,F(M(i),i,t)),(-9,unit))
        eq((beta,P(h(i),t)),(beta,P(Qb(i),t)),(-alpha,P(M(j),t)))
        for b in sorted(notin(i)):
            assert info(R(i,b),j)<=star(i)
            eq((beta,F(R(i,b),i,U[i])),(-2,unit))
            eq((alpha,F(M(i),i,t)),(-beta,F(R(i,b),j,t)))
            for c in A:
                assert not info(R(i,b),c)&Tparts
                assert info(R(i,b),c)&corners<=star(i)
                eq((beta,F(R(i,b),c,t)),(-alpha,F(N(i),c,t)))
                eq((beta,F(R(i,b),c,t)),(-beta,F(Qb(i),c,t)))
        for c in I:
            eq((alpha,F(M(i),c,t)),(alpha,F(M(j),c,t)),(-alpha,F(M(i),i,t)))
print('PASS supports, all 3 R choices, scaled V identities, caps and symmetry')
# Recover the two barycentric parameter vectors from the scaled deficit.
# The same extraction is used in variation/premises.py.
def deficit(i,b):
    v=word(0,0,0,*notin(i))
    terms=[lin((best,unit),(-1,row(prep)))for (w0,t0),(best,prep,n0)in cost.items()if t0==b and word(*w0)==v]
    for t in terms[1:]:eq((1,t),(-1,terms[0]))
    return terms[0]
pvec={}
qvec={}
for i in I:
    e=[deficit(i,t)for t in sorted(notin(i))]
    for z in e[1:]:eq((1,z),(-1,e[0]))
    pvec[i]=lin((Q(1,4),e[0]),(-1,unit))
    qvec[i]=lin((1,deficit(i,0)),(-1,e[0]),(-4,unit))
for v in [pvec,qvec]:eq(*[(1,z)for z in v.values()],(-1,unit))
for i in I:
    eq(*[(alpha,F(M(i),i,V(i,j)))for j in notin(i)],(-2,unit),(-4,pvec[i]))
    assert info(Pstar(i),i)<=Tparts
    for j in notin(i):
        t=word(0,0,0,j)
        eq((beta,F(Pstar(i),i,t)),(1,qvec[j]),(-1,unit))
        for c in notin(i,j):
            eq((alpha,F(N(i),c,t)),(1,qvec[j]),(-1,unit))
for x,y in combinations([f(i)for f in (N,Pstar)for i in I],2):
    assert any(not info(x,c)&info(y,c)for c in A)
for x,y in combinations([M(i)for i in I]+[R(i,t)for i in I for t in notin(i)],2):
    if x[0]==y[0]:continue
    assert any(not info(x,c)&info(y,c)for c in A)
print('PASS barycentric parameters, degrees, T markers and input separations')
# A second proof of the positive cancellation uses only two prepared rows per index
# and the pair P*,h. Auxiliary rows are pure and reachable without any special labels.
def pair(i,j):
    t=V(i,j)
    return lin((beta,P(h(i),t)),(beta,P(Pstar(i),t)),(Q(45,112),P((K[i]+2,0),t)),(-Q(15,112),P((W[i],0),t)))
for i,j in combinations(I,2):
    eq((1,pair(i,j)),(1,pair(j,i)),(-24,unit))
for i in I:
    for z in [(K[i]+2,0),(W[i],0)]:
        assert z in pure and info(z,-2)==star(i)|{U[i]}
print('PASS 6 edge balances with constant 24 and 8 pure auxiliary branches')
# Reconstruct the binary support of every possible charging choice, without
# assuming that the same p edge must witness all indices.
for mask in range(16):
    t={j for j in I if mask>>(j-1)&1}
    slots=[len(t-{j})for j in I]
    low=4+4-len(t)+sum(r+(r<3)for r in slots)
    assert low==[12,14,16,17,16][len(t)]
print('PASS 16 coverage patterns, minimum by number of covered indices 12,14,16,17,16')
# Signed row with an independent selection of histories. Raw masses on state indices.
ref=folder.parent/'refute180/step186/static187.json'
assert sha256(ref.read_bytes()).hexdigest()=='7f0f02c75da2e1a3ceeb128e7dd903e87ca7b5e2b47a91052d453cf0ec295f54'
layers=json.loads(ref.read_text())['layers']
assert layers[0]==json.loads((root/'exact/data/machine179.json').read_text())['layers'][0]
def mu(w):
    w=tuple(int(c)for c in w)
    v=layers[0][Y.index(word(*w[:5]))]
    out=Counter()
    for part in (v['next_skip'],v['next_read'][w[-1]]):
        for k,r in part.items():
            n=672*Q(r)
            assert n.denominator==1
            out[int(k)]+=int(n)
    assert sum(out.values())==672
    return out
rows=[mu(y+(c,))for y in Y for c in A]
noK=[r for r in rows if not r.keys()&set(K.values())]
special={K[i]+d for i in I for d in (0,1)}
assert len(noK)==561 and set.union(*(set(r) for r in noK))==set(range(179))-special
assert {(K[i]+d,0)for i in I for d in (0,1)}<=exc
m1=['002344','001344','001244','001233']
m2=['012344','001234']
assert set(mu(m2[1]))&special==set(K.values())
assert all(mu(m2[1])[K[i]]==82 for i in I)
for i,w in enumerate(m1,1):
    m0=mu(w)
    assert {k:m0[k]for k in m0 if k in special}=={K[i]:82,K[i]+1:92}
row0=sum((mu(w)for w in m1+m2[:1]),Counter())
row0.subtract(mu(m2[1]))
assert all(v>=0 for v in row0.values())
assert all(row0[K[i]]==0 and row0[K[i]+1]==92 for i in I)
print('PASS histories',m1,m2,'support size',len(+row0),'full outside',len(noK),179-len(special))
# When two V-preparations on star i move, putting i in place of
# 4 eliminates every compatible nonpure contributor except P*_i.
for d in I:
    def swap(w):
        p={4:d,d:4}
        return ''.join(str(p.get(int(c),int(c)))for c in w)
    y=sum((mu(swap(w))for w in m1+m2[:1]),Counter())
    y.subtract(mu(swap(m2[1])))
    assert all(v>=0 for v in y.values())
    assert all(y[K[i]]==0 and y[K[i]+1]==92 for i in I)
    for j,k in combinations(notin(d),2):
        tags={(s,t)for s in +y for t in (0,-1)
              if {(-2,V(d,j)),(-2,V(d,k))}<=sp[s,t]and (s,t)not in pure}
        assert tags=={Pstar(d)}
print('PASS 4 permuted signed rows, 12 rigidity checks on the second mover')
# Incidences of the reference T. No label response is fixed.
nlabels=len(layers[2])
Tr={}
uses=defaultdict(set)
for s0,r0 in enumerate(layers[1]):
    for b0,row in [(-1,r0['next_skip']),*enumerate(r0['next_read'])]:
        if not row:
            Tr[s0,b0]={}
            continue
        z=s0,b0
        assert z in sp
        Tr[z]={int(l):Q(x)*56 for l,x in row.items()}
        for l in Tr[z]:uses[l].add(z)
assert len(uses)==nlabels==187
gamma=Q(45,112)
def aux(i,d=2):return (K[i]+d,0)
def a4(i):return [aux(i,d)for d in (3,4,5)]+[(W[i],0)]
def rare(i):return [(-1,skip(i)),*[(-2,V(i,j))for j in notin(i)]]
for i in I:
    a=aux(i)
    for t in rare(i):
        eq((4,pick(a,t)),*[(-1,pick(z,t))for z in a4(i)])
    eq((beta,S(h(i),skip(i))),(beta,S(Qb(i),skip(i))),(-9,unit))
    eq((alpha,S(N(i),skip(i))),(gamma,S(a,skip(i))),(-9,unit))
    A0=lin((beta,S(Qb(i),skip(i))),(beta,P(Qb(i),U[i])))
    us=lin(*[(beta,P(Qb(i),V(i,j)))for j in notin(i)])
    hs=lin(*[(beta,P(h(i),V(i,j)))for j in notin(i)])
    eq((1,A0),(1,us),(-3,unit))
    eq((1,hs),(1,us),(-beta,mass(K[i]+1)),(12,unit))
    for j in notin(i):
        v=V(i,j)
        eq((alpha,P(N(i),v)),(alpha,P(N(j),v)),(alpha,F(M(i),i,v)),(gamma,P(a,v)),(gamma,P(aux(j),v)),(-9,unit))
        eq((beta,P(R(i,j),v)),(-beta,P(Qb(i),v)))
print('PASS auxiliary, skip, H and N identities')
for k0,i in zip([119,129,132,141],I):
    z=k0,i
    assert info(z,0)=={U[0]} and not (info(z,-2)&corners)
    for j in I:
        eq((1,F(z,j,U[j])),(-Q(4,9)*(j!=i),unit))
print('PASS rank 4 on auxiliary diagonal rows')
Ns={N(i)for i in I}
ed={h(4),R(4,2),R(4,3)}
def ambient(l):return set.union(*(sp[z]for z in uses[l]-Ns))
def bans(l,t):return {z for z in uses[l]-Ns if t not in sp[z]}
def rigid(l,t,rule=None):
    assert t in ambient(l)
    assert all(len(b:=bans(l,v))>=3 or (rule and len(b)>=2 and rule(b)) for v in ambient(l)-{t}),l
for l in range(162):
    zzs=uses[l]-Ns
    # After one more deletion no low label used on h with a V preparation can
    # carry a second coordinate, of any kind.
    for v in corners:
        t=(-2,v)
        if len(bans(l,t))<=1:
            assert all(len(bans(l,t)|bans(l,y))>=2 for i in I if t in sp[h(i)] for y in (ambient(l)&sp[h(i)])-{t}),l
    assert len(zzs-exc)>=3 and len(bans(l,(0,U[0])))>=3
    for v,w in combinations(corners,2):
        assert len(bans(l,(-2,v))|bans(l,(-2,w)))>=3
print('PASS old labels 0..161 exclude F_V, F_T, F0(U0) and all V pairs')
units={126:(-2,V(3,4)),127:(-2,V(2,4)),128:(-2,V(2,3)),129:(-2,V(1,4)),130:(-2,V(1,3)),131:(-2,V(1,2)),20:(-1,skip(4)),134:(-2,U[4]),135:(-2,U[3]),137:(-2,U[2]),139:(-2,U[1])}
for l,t in units.items():rigid(l,t)
rigid(29,(-1,skip(1)),lambda b:not b&(ed|{aux(2),aux(4)}))
for i,l in [(2,23),(3,21)]:rigid(l,(-1,skip(i)),lambda b:h(1)not in b)
assert len(bans(23,(-2,V(2,4))))>=3
assert Tr[h(1)]=={186:Q(24)/beta}
for i,l,vector in [(2,23,[4,5,2]),(3,21,[0,2,7]),(4,20,[5,4,0])]:
    assert set(Tr[h(i)])-{l}<=set(units)
    assert sum(Tr[h(i)].values())*beta==24
    assert [beta*sum(t for k,t in Tr[h(i)].items()if units.get(k)==(-2,V(i,j)))for j in sorted(notin(i))]==vector
print('PASS rigid pure labels and h rows')
for i,j in [(2,4),(4,2),(3,1),(4,3)]:
    z=R(i,j)
    l0=170+5*(i-1)
    assert l0 in Tr[z]
    v=V(i,j)
    for l in set(Tr[z])-{l0}:
        assert l<162 and len(bans(l,(-2,v)))>=3
print('PASS unique R suppliers on edges 24,42,31,43')
for z,l,m in [(aux(2),127,7),(aux(4),126,7),(aux(1),130,Q(9,2)),(aux(1),29,9)]:
    assert gamma*Tr[z][l]==m
for i,l,m in [(1,29,9),(2,127,7),(1,130,Q(9,2)),(4,126,7)]:
    assert gamma*sum(Tr[z].get(l,0)for z in a4(i))==4*m
assert {z for z in a4(2)if 127 in Tr[z]}=={aux(2,5),(W[2],0)}
print('PASS direct and indirect auxiliary contributions')

# All four N rows stay free in this stronger relaxation, even at budget 0.
for i in I:
    l=167+5*(i-1)
    assert set(Tr[N(i)])=={l} and uses[l]=={N(i)}
    Tr.pop(N(i))
    uses.pop(l)
supp={l:set.intersection(*(sp[z] for z in uses[l])) for l in uses}
ID={key:i+100000 for i,key in enumerate((l,t) for l in sorted(supp)for t in sorted(supp[l]))}
assert max(allow)<100000 and len(ID)==1167
rels=[]
for z,g in Tr.items():
    for t in sorted(sp[z]):
        f={ID[l,t]:-v for l,v in g.items()if t in supp[l]}
        rels.append(lin((1,pick(z,t)),(1,f)))
for l in sorted(supp):
    for c in A:
        rels.append(lin((1,{ID[l,t]:1 for t in supp[l] if t[0]<0 or t[0]==c}),(-1,unit)))
for s0 in range(len(layers[1])):
    rels.append(lin((1,mass(s0)),(-sum(Tr.get((s0,-1),{}).values()),unit)))
before=len(basis.by)
basis.fill(rels,ignore=(-1,))
assert len(basis.by)-before==2954 and basis.reduce(unit)==unit
print('PASS fixed non-N rows',len(rels),'equations',len(ID),'new label variables, rank added',len(basis.by)-before)
def weighted(z,f):return lin((f[1],P(z,f[0])))
def corner(i,j):return weighted(Qb(i),(V(i,j),beta))
def hh(i,j):return weighted(h(i),(V(i,j),beta))
def nn(i,j):return weighted(N(i),(V(i,j),alpha))
def ww(i,j):return weighted(Pstar(i),(V(i,j),beta))
def label(l,t):return {ID[l,t]:1} if (l,t)in ID else {}
def neq0(z):
    assert not basis.reduce(z)
hh2={2:[4,5,2],3:[0,2,7],4:[5,4,0]}
d={1:[Q(9,2),3,12],2:[12,12,0],3:[12,0,12],4:[10,12,0]}
totals={(1,2):21,(1,3):Q(39,2),(1,4):23,(2,3):18,(2,4):19,(3,4):19}
for i in I:
    base=166+5*(i-1)
    for z,l in [(M(i),base),(Pstar(i),base+2),(Qb(i),base+3)]:
        assert set(Tr[z])=={l}
    for l in (base,base+2,base+3):
        assert len(uses[l])==1
    assert uses[base+4]=={R(i,j)for j in notin(i)}
    rs=[2,3,5,5][i-1]
    eq(*[(1,corner(i,j))for j in notin(i)],(-(rs-2),unit),*[(rs,label(base+4,t))for t in [(-1,skip(i)),(-2,U[i])]])
    if i!=1:
        for t in [(-1,skip(i)),(-2,U[i])]:neq0(label(base+4,t))
    for k,j in enumerate(sorted(notin(i))):
        v=V(i,j)
        if i!=1:eq((1,hh(i,j)),(-hh2[i][k],unit))
        else:
            assert set(Tr[h(i)])=={186}
            eq((1,hh(i,j)),(-24,label(186,(-2,v))))
        eq((1,nn(i,j)),(1,ww(i,j)),(-1,corner(i,j)),(-d[i][k],unit))
        eq((1,corner(i,j)),(-rs,label(base+4,(-2,v))))
        eq((1,corner(i,j)),(1,corner(j,i)),(1,hh(i,j)),(1,hh(j,i)),(alpha,F(M(i),i,v)),(-9,unit))
        eq((alpha,F(M(i),i,v)),(-rs,label(base+4,(j,v))))
        if i<j:eq((1,ww(i,j)),(1,ww(j,i)),(1,hh(i,j)),(1,hh(j,i)),(-totals[i,j],unit))
print('PASS fixed scaled h rows',hh2,'r sums',0,1,3,3,'w+h two-sided totals',list(map(str,totals.values())))
print('PASS fixed n+w-r rows',d,'12 direction markers, h1 support and all R versions')

# Combine the analytic case bounds with the mandatory unchanged N count.
limits=[]
for k in range(8):
    values=[]
    for b0 in range(k+1):
        for s0 in range(5):
            if b0+s0>k:continue
            base_bound=14+(4-s0)
            if b0==0:
                value=max(18,base_bound+1) # two P* movers and h1
            elif b0==1:value=max(16,base_bound)
            elif b0==2:value=max(15,base_bound)
            else:value=base_bound
            values.append(value)
    limits.append(min(values))
assert limits==[19,18,17,16,16,15,15,14]
print('PASS arithmetic after case bounds, budgets 0..7',limits)

