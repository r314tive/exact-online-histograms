"""Extra checks extending section 9 to arbitrary distinct j,k in J.
Uses common/rows.py for the exposed-face equations. Run from U.
"""
import os,runpy,sys,platform,hashlib,gzip,json
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations,combinations_with_replacement
assert __debug__
os.chdir(Path(__file__).resolve().parents[1])
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
for path in ['common/rows.py','../constrained/face_check.py','../constrained/relax_bare.py','../constrained/mean-face.json','../exact/data/machine179.json']:
    print(path,hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
c=runpy.run_path('common/rows.py')
K,t0,sp,unit,P,S,eq,word,U,Y,A,I=[c[k] for k in ['K','W','sp','unit','P','S','eq','word','U','Y','A','I']]
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
machine=json.load(open('../exact/data/machine179.json'))['layers'][0]
def delta(v,part):
    g,h=part
    if g==-2:return 3*int(h==v)
    if g==-1:return -sum(1+v.count(t)for t in A if h==word(*v,t))
    return 0
def readlaw(row):
    return tuple((a,Y[int(t)],Q(u)) for a,d in enumerate([row['skip']]+row['read'],-1) for t,u in d.items())
def at(row,v):
    D={(a,y):t for a,y,t in row}
    return 3*min(D.get((g,word(*v,g)),0) for g in A)-sum((1+v.count(g))*D.get((-1,word(*v,g)),0) for g in A)
old={}
for a in 'ABC':
    for q in '01':
        doc,ax=json.load(gzip.open('moving21/'+a+'-'+q+'.json.gz'))
        assert {j for _,j,*_ in ax}.isdisjoint({*range(166),187})
        for l in (*range(166),187):
            v=readlaw(doc['layers'][2][l])
            assert old.setdefault(l,v)==v
assert len(set(old.values()))==167
for b,x,s in permutations((2,3,4)):
    # s and 1 are the two omitted indices of a_x.
    n=word(b,2,3,4)
    a=word(0,b,b,x)
    y=word(0,0,b,b,x)
    sigma=word(*U[s],b)
    G=lambda r:delta(a,r)-delta(n,r)
    for l,row in old.items():assert at(row,a)==at(row,n)
    for i,k in K.items():
        for br in [(k,-1),(k,0),(k+1,-1),(k+1,0),(k+1,i)]:
            assert all(G(z)==0 for z in sp[br]),(b,x,s,i,br)
    k=lambda i:(K[i],b)
    Z=lambda i:(K[i]+2,b)
    for br in (k(1),k(s),Z(1),Z(s)):
        for t in sp[br]:
            want=3*(t==(-2,a))-2*(t==(-1,y))-(br in (k(s),Z(s)) and t==(-1,sigma))
            assert G(t)==want,(b,x,s,br,t,G(t),want)
        if br in (Z(1),Z(s)):assert (-1,y)not in sp[br]
    eq((-9,unit),(alpha,S(k(1),y)),(alpha,S(k(s),y)))
    eq((-9,unit),(alpha,S(k(s),sigma)),(gamma,S(Z(s),sigma)))
    eq((-9,unit),*((scale,P(fn(u),a))for u in (1,s) for scale,fn in [(alpha,k),(gamma,Z)]))
    for j,h in ((1,s),(s,1)):
        # Prefix omits j, and common terminal input equals b.
        first=(0,h,h,b,b)
        r=machine[Y.index(word(*first))]
        mass=sum(Q(z.get(str(K[j]+2),0))for z in (r['next_skip'],r['next_read'][x]))
        assert 672*mass==40 and j not in (*first,x,b)
        assert tuple((*first,x)).count(0)==1
    # Slack identity and inferred beta <= 47/8 for every branch.
    for j in (1,s):
        extra=[word(0,b,b,h)for h in I if h not in (b,j)]
        R=(K[j]+1,b); T=(K[j]+1,j); X=(t0[j],b)
        eq((2,unit),(beta,P(R,U[j])),(-beta,P(T,U[j])),(beta,S(R,word(b,*U[j]))),
           *((omega,P(X,v))for v in extra),*((-gamma,P(Z(j),v))for v in extra))
        eq((-Q(47,8),unit),(beta,P(R,U[j])),(-beta,P(T,U[j])),
           *((gamma/4,P((K[j]+i,b),U[j])) for i in range(3,6)),
           (omega/4,S(X,word(b,*U[j]))),*((omega/4,P(X,v))for v in extra))
    # Additional column for using s and x as the desired pair excluding 1.
    aa=word(0,b,b,1)
    eq((-9,unit),*((scale,P(fn(u),aa))for u in (s,x)for scale,fn in [(alpha,k),(gamma,Z)]))
    print('PASS b,x,s',b,x,s,'all 167 old laws, four branch tests, 20 mover branches, both six-letter witnesses, both slack identities',flush=True)
print('PASS extension to arbitrary high beta pair, finite inputs only')
