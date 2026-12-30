"""Support and equality tests for the lower bound. No reference decoder used in part 1."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('tsys.py'))).items()if not k.startswith('__')})
N=lambda i:(K[i],0)
Zs=lambda i:(K[i]+1,0)
Tpart=lambda i:word(0,0,0,i)
def out(s,c):return {v if a==-1 else word(*v,c) for a,v in s if a in (-1,-2,c)}
def Fparts(s,c):return {v for a,v in s if a==c}
def branch_labels(t):
    s,c=t
    m=middle[s]
    row=m['next_skip']if c==-1 else m['next_read'][c]
    return {int(l)for l,v in row.items()if Q(v)>0}
def rpossible(s):return all(Fparts(s,c) for c in A)
for i in I:
  assert sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,j))for j in notin(i)}
  for j in notin(i):
    assert U[i] not in Fparts(sp[Qb(j)],i)
  for j in I:
    assert not {V(i,x)for x in notin(i)}<=Fparts(sp[Qb(j)],i)
  for j in notin(i):
    a,d=sorted(notin(i,j))
    assert {(-2,V(i,j)),(-2,V(i,a))} - sp[M(j)]
    common=set.intersection(sp[N(i)],*(sp[R(i,m)]for m in notin(i)))
    assert out(common,j)&out(sp[h(j)],j)=={skip(i)}
    for c in A:
        assert out(sp[M(i)],c)&out(sp[M(j)],c)=={word(*V(i,j),c)}
        common=set.intersection(*(out(sp[t],c)for t in (N(i),Zs(i),N(j),Zs(j))))
        allowed={word(0,0,0,x,c) for x in (a,d)}|{word(0,0,0,a,d),word(*V(i,j),c)}
        assert common==allowed,(i,j,c,common,allowed)
    # alpha times the summed T residual at N_i, c=0, equals three F0(H,U_i)
    eq(*[(Q(123,112),F(N(i),0,Tpart(t)))for t in notin(i)],(-3,F(H,0,U[i])))
print('PASS universal support tests and alpha sum F0(N_i,T_j) = 3 F0(H,U_i)')
assert (len(Trows),len(var),len(eqs),rank)==(436,1316,23980,1275)
for i in I:
    print('fixed T',i,'h & N',sorted(branch_labels(h(i))&branch_labels(N(i))))
    assert branch_labels(h(i))&branch_labels(N(i))==({186}if i==1 else set())
    lv=162+5*i
    assert {l for l in branch_labels(N(i)) if any(v==Tpart(j)and c>=0 for c,v in supp[l]for j in notin(i))}=={lv}
    assert not b.reduce(lin(*[(1,rowof(lv,0,Tpart(j)))for j in notin(i)]))
s=runpy.run_path(str(Path(__file__).resolve().parents[1]/'optimal/construct.py'))
for i,j in product(I,repeat=2):
    ll=s['emit'](tuple(int(i==t)for t in I),tuple(int(j==t)for t in I),cut=1)['layers'][2]
    for k in notin(1):
        vals=[Q(ll[167]['read'][c].get(str(Y.index(word(*Tpart(k),c))),0))for c in A]
        assert vals[0]==min(vals)
print('PASS fixed T anchor root 1, E1 label 167, F0(E1,T_j)=0 for all j and all decoders')
