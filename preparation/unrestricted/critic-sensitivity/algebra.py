"""Small exact checks for local algebra and observable events in yspre02, sections 1–7."""
import os,platform,sys
from itertools import permutations, combinations, product
from fractions import Fraction as Q
from collections import Counter
assert __debug__
print(platform.platform(),platform.machine(),sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))

class Form:
    """Linear polynomial, key '' denotes constant."""
    def __init__(self,x):
        self.x=({k:v for k,v in x.items() if v} if isinstance(x,dict)
                 else {x:Q(1)} if isinstance(x,str) else {'':Q(x)} if x else {})
    def __add__(self,p):
        c=Counter(self.x)
        c.update(form(p).x)
        return Form(dict(c))
    __radd__=__add__
    def __mul__(self,a):
        return Form({k:Q(a)*v for k,v in self.x.items()})
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,p):return self+(-p)
    def __rsub__(self,p):return p+(-self)
    def __truediv__(self,q):return self*Q(1,q)
    def __eq__(self,p):return self.x==form(p).x
    def __repr__(self):return str(self.x)
def form(x):return x if isinstance(x,Form) else Form(x)
def sym(*v):return Form(str(v))
def h(*digits):return tuple(sorted(digits))
I=(1,2,3,4)
def U(i):return h(0,*(t for t in I if t!=i))
def W(i):return h(0,*U(i))
def V(i,j):return h(0,0,*(t for t in I if t not in (i,j)))
def add(v,c):return h(*v,c)
def outside(*indices):return tuple(t for t in I if t not in indices)
def pairs(S):return permutations(S,2)

# At a vertex, active x-edges form a star. Each leaf has a single
# incident edge, so its directed value in [C] is 0 or 1 even over R.
direct={}
for s,c in product(I,repeat=2):
    J=outside(s)
    choices=[]
    for flags in product((0,1),repeat=3):
        y=Counter()
        for i,x in zip(J,flags,strict=True):
            y[i,s],y[s,i]=x,1-x
        if all(sum(y[i,j] for j in outside(i))==int(i!=c) for i in I):
            choices.append(y)
    assert len(choices)==1
    direct[s,c]=choices[0]
for i,j,k,l in permutations(I):
    assert direct[i,k][i,k]==direct[k,k][i,k]==direct[j,k][i,j]==1
    assert add(V(i,k),k)==W(i)
    assert add(V(i,j),i)==W(j)!=W(i)
    assert len({add(V(i,j),k),add(V(i,l),k),W(i),add(U(i),k)})==4
    assert add(V(i,j),k).count(k)==2
    # In block i, centre j and outside row k, the other outside index is l.
    # The form on omitted pair {k,j} has old part 0iil and skip iU_k
    # with coefficient -1. The form on omitted pair {0,j} misses this skip.
    y=add(U(k),i)
    n=h(i,i,k,l)
    a=h(0,i,i,l)
    assert not any(add(n,c)==y for c in range(5))
    assert [(c,1+a.count(c)) for c in range(5) if add(a,c)==y]==[(j,1)]
    for v in (n,a,h(0,i,i,k)):
        assert sum(1+v.count(c) for c in range(5) if add(v,c)==add(U(j),i))==1
print('PASS 16 directed star orientations, 24 ordered label and local-form checks')

# Verify the dual from [C] 8.1 independently, including cancellations
# when the skip and preparation of each label are arbitrary.
for i in I:
    def obs(last,word,q):
        s=0 if i in word or len(set(word))==2 else sym('S',word,q)
        if last not in word:return s
        row=list(word)
        row.remove(last)
        j=row[-1]
        assert j in I and j!=i and row[:3]==[0]*3
        residual=0 if last==i else 1-int(q==j)-int(last==j and q==i)
        return s+sym('P',j,q)+residual
    def event(u,v,last,a,b):
        return sum(obs(last,word,u)-obs(last,word,v) for word in (a,b))
    def part(a,b):return h(0,0,0,a,b)
    total=0
    for j,k,l in permutations(outside(i)):
        total+=event(j,k,i,part(i,j),part(k,l))
        total+=event(i,j,k,part(j,k),part(k,l))
        total+=2*event(j,i,k,part(k,k),part(j,l))
    assert total==6*3
    for q,c in product(I,outside(i)):
        assert sum(1-int(q==j)-int(c==j and q==i) for j in outside(i))==2
print('PASS q dual = 3, 4 indices, all nuisance coefficients cancel; residual T total = 2 at c != i')

for r in I:
    J=outside(r)
    # Triangle relation with free directed splittings and free constant row sums.
    v={}
    b={(i,j):sym('b',i,j) for i,j in combinations(J,2)}
    for t in I:
        for i,j in combinations(J,2):
            v[i,j,t]=sym('v',i,j,t)
            v[j,i,t]=2*int(t not in (i,j))+b[i,j]-v[i,j,t]
        for i in J:
            v[i,r,t]=sym('c',i)-sum(v[i,j,t] for j in J if i!=j)
    Q0=sum(v[i,j,j] for i,j in pairs(J))
    E=lambda i,j:2+v[i,r,i]-v[i,r,j]
    for i,j,k in permutations(J):
        assert E(i,j)+E(k,j)==6-sum(b.values())+Q0
        # The edge balance imposes Delta(G_ri) = E_ij even if H_ri moves.
        G=lambda t:9-2*int(t in (r,i))-v[i,r,t]-sym('m+H',i)
        assert G(j)-G(i)==E(i,j)
    # Independent ordered-pair sums in Lemma 4.1.
    z=lambda j,p:sym('prep',j,p)
    g=lambda j,p:sym('g',j,p)
    t=lambda p:sum(z(j,p) for j in J)
    V0=sum(z(j,j) for j in J)
    bar=sum(t(j) for j in J)/3
    cols=lambda k:sum(z(j,k)+g(j,k)-z(j,j)-g(j,j) for j in J)
    assert sum(2+t(k)-z(j,k)-t(r)+z(j,r) for j,k in pairs(J))==12-4*t(r)+3*bar+V0
    assert sum(g(j,k)-g(j,j) for j,k in pairs(J))==sum(cols(k) for k in J)-3*bar+3*V0
    assert sum(sym('d',j) for j,k in pairs(J))==2*sum(sym('d',j) for j in J)
print('PASS (17) two falls, (27)–(29) ordered-pair sums, all four r')

e,D,eps,V0,R=(sym(x) for x in ('E','D','eps','V','R'))
K0=5+e+D
assert 3*(8+12*K0+4*eps+4*V0)-4*R==28*e+36*D+8*eps+12*V0+4*(51+2*e+eps-R)
T,s,Zb,Xb=(sym(x) for x in ('T','s','Zb','Xb'))
assert T-2-s+Zb-Xb+(9-s)/3==T+1+Zb-Xb-4*s/3
tb,tc,te=(sym(x) for x in ('Tb','Tc','Te'))
assert Q(1,2)-eps+Q(9,2)-2*(tb-2)+2-2*(tc+te)==7-2*(tb+tc+te-2)-eps
delta=sym('delta')
assert 1+1-delta-(1-delta)/2+Q(1,3)==Q(11,6)-delta/2
assert Q(11,6)-delta/2-(2-(1-delta)/2)==Q(1,3)-delta
assert (Q(11,6)-delta/2)+(2+delta/2)==Q(23,6)
assert (Q(25,2)/49)==Q(25,98)>Q(2,9)
assert Q(5,2)/Q(2,9)==Q(45,4)
assert 51-3*Q(45,4)==Q(69,4)
assert (2+Q(1,6))/Q(2,9)==Q(39,4)
print('PASS local U transfer, (40) slack decomposition, delta and flat-case arithmetic')

# Rigidity bounds in the affine hull of the simplex. No interpolation
# of decoder functions or of edge variables in the interior is assumed.
w,pi,pj,pk=(sym(x) for x in ('w','p_i','p_j','p_k'))
pl=1-pi-pj-pk
def Wr(pk):return w-Q(7,3)+5*(pi+pk)/3
def Jr(pj):return Q(1,3)+5*pj/3
assert Wr(pk)+Jr(pj)+Jr(pl)==w
assert Wr(pk)==w-Q(2,3)-5*(1-pi-pk)/3
assert Jr(pj)==2-5*(1-pj)/3
s=w-(8+pi)/3
assert sum(Wr(p) for p in (pk,pj,pl))==3*s+(w-2-s)+2*(1+2*pi)
assert ((1+2*pi)+(1+2*pk)-(1+2*pj)-(1+2*pl))/2==pi+pk-pj-pl
print('PASS slice lower bounds, pair-degree difference, sum for the skip')

B=lambda d:Q(3)/(150-4*d)
g1=lambda d:Q(11,6)/(d-4)
g2=lambda d:Q(23,6)/d
f1=lambda d:Q(4)/d
p9=lambda d:Q(9)/d-Q(3,2)
q9=lambda d:Q(5,3)/d
p8=lambda d:Q(15,2)/d-1
q8=lambda d:Q(17)/d-3
assert [B(d) for d in (5,Q(9,2),4,7,Q(96,13),Q(69,4),Q(119,6))]==[Q(3,130),Q(1,44),Q(3,134),Q(3,122),Q(13,522),Q(1,27),Q(9,212)]
assert g1(7)==Q(11,18) and g1(Q(23,3))==g2(Q(23,3))==Q(1,2)
assert g2(Q(69,4))==Q(2,9)
assert f1(Q(96,13))==g1(Q(96,13))
assert p9(Q(44,9))==q9(Q(44,9)) and q9(Q(35,3))==Q(1,7)
assert p8(Q(19,4))==q8(Q(19,4))==Q(11,19)
assert q8(5)==Q(2,5) and p8(Q(9,2))==Q(2,3) and p9(4)==Q(3,4)
assert [f1(5),q8(5),q9(5)]==[Q(4,5),Q(2,5),Q(1,3)]
assert g1(Q(15,2))==Q(11,21)<f1(Q(15,2))
assert Q(35,3)+Q(7*7,6)==Q(119,6)
print('PASS cap conversions, reported examples and named breakpoints through the stated intervals')
