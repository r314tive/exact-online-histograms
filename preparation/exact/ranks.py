"""Layer ranks for one additional scalar, over the rationals.

Start with a fixed-letter ordinary response matrix and the only extra
F-functions in the decision/answer law (Paper B, §2). Extend with terminal
prepared masses computed by testing the machines. Repeat on order pairs with
equal counts. This check is intentionally separate from nonnegative width.
"""
from pathlib import Path
from math import comb,prod,lcm,gcd
from itertools import combinations_with_replacement,product
from fractions import Fraction as Q
import hashlib,runpy
if not __debug__: raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
for row in (here/'SOURCES.sha256').read_text().splitlines():
    d,p=row.split('  ')
    assert hashlib.sha256((here/p).read_bytes()).hexdigest()==d
model=runpy.run_path(str(here/'model.py'))
def rank(rows):
    # Sparse fraction-free elimination over Z, removing content.
    piv={}
    for line in rows:
        L=lcm(*(x.denominator for x in line))
        r={i:int(x*L) for i,x in enumerate(line) if x}
        while r:
            j=min(r)
            if j not in piv:
                g=gcd(*r.values())*(1 if r[j]>0 else -1)
                piv[j]={i:v//g for i,v in r.items()}
                break
            p=piv[j]
            a,b=p[j],r[j]
            r={i:z for i in r.keys()|p.keys() if (z:=a*r.get(i,0)-b*p.get(i,0))}
    return len(piv)
def add(w,i):return w[:i]+(w[i]+1,)+w[i+1:]
def f(z):return min(prod(z[:i]+z[i+1:]) for i in range(len(z)))
def audit(name,required=None):
    k,rows,gaps=table(name)
    N=comb(2*k-1,k)
    H=[tuple(q.count(i) for i in range(k)) for q in combinations_with_replacement(range(k),k)]
    assert len(H)==N
    def law(z):
        target=add(z,0)
        return tuple(prod(comb(a,b) for a,b in zip(target,h)) for h in H)
    def row(z):
        if sum(z)==k+1:return law(z)+tuple(f(add(z,j)) for j in range(k))
        return law(z)+(f(z),)
    def prepared(z,gap):return comb(k+2,k-1)-k*f(z)-gap*comb(k+3,3)
    r1={}
    r2={}
    for word,(gap,count) in gaps.items():
        b=int(word[-1])
        w=word[:-1]
        z=tuple(w.count(str(i)) for i in range(k))
        past=add(z,b)
        v=prepared(past,gap)
        assert v>=0 and count>=k
        r1.setdefault(z,{}).setdefault(w,{})[b]=v
        r2.setdefault(past,{})[word]=(v,)
    def layer(t,R,dim):
        fixed={z:row(z) for z in R}
        assert len(fixed)==comb(k+t-1,t)
        A=rank([r[:N] for r in fixed.values()])
        B=rank(fixed.values())
        assert (A,B)==(N,N+dim)
        allrows=[]
        diffs=[]
        for z,group in R.items():
            first=None
            for values in group.values():
                v=tuple(values[i] for i in range(dim))
                if first is None:first=v
                allrows.append(fixed[z]+v)
                diffs.append(tuple(a-b for a,b in zip(v,first)))
        D=rank(diffs)
        C=rank(allrows)
        assert B+D<=C<=B+dim
        return (A,B,C,D)
    a=layer(k+1,r1,k)
    b=layer(k+2,r2,1)
    if required:
        assert a==(N,N+k,N+2*k,k) and b==(N,N+1,N+2,1)
    print('PASS',name,'width',max(rows),'(ordinary, joint, augmented, equal-count differences)',a,b)
    return a,b

def table(name):
    doc=model['load']((here/'data'/(name+'.json')).read_bytes())
    sizes,peaks,gaps,tested,counts=model['run'](doc)
    assert peaks[:2]==[0,0]
    return doc['k'],sizes,gaps

def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def ternary():
    # The determinant is multi-affine and hence bounded by its 64 corner values.
    values=[]
    for z in product(range(2),repeat=6):
        a,b,c,d,e,g=z
        M=((2,a,b),(c,2,d),(e,g,2))
        values.append(det(M))
        assert rank(M)==3
    assert min(values)>0
    print('PASS ternary determinant, 64 corners, actual range',min(values),max(values))

if __name__=='__main__':
    ternary()
    for name in ('reference3','small3','reference4','small4','reference281','local186','weighted181','machine179'):
        audit(name,name not in ('weighted181','machine179'))
