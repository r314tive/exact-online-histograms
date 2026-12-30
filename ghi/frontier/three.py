"""Upper bound from the last three positions, and sharpness with a free start.

All arithmetic uses integers scaled by 18,018. A * denotes an unobserved
position. The upper bound allows arbitrary machines before the last three.
Sharpness below concerns the smaller experiment with twelve known letters.
"""
from pathlib import Path
import sys,json
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from upper import N,OUT,A,PAIRS,inc,common,residual,law,meet,hist
S=-1
ALL=(S,*A)
Y=range(126)

def bound(x):
    u=[inc(x,i) for i in A]
    y={(i,j):inc(u[i],j) for i,j in PAIRS}
    c=N-sum(common(x))
    d=[N-sum(common(v)) for v in u]
    # p: two skips by step 14. e: three by 15. s[k]: last two, given k.
    p=sum(meet(common(v) for v in u))
    e=sum(meet(common(v) for v in y.values()))
    s=[sum(meet(common(y[k,l]) for l in A)) for k in A]
    values={ij:[] for ij in PAIRS}
    for a in A:
        m={ij:residual(xij,a) for ij,xij in y.items()}
        P={ij:law(inc(xij,a)) for ij,xij in y.items()}
        # Even at the special pair, the read contribution is at most P.
        L={(i,j):meet([P[i,j]]+[m[k,j] for k in A if k!=i]) for i,j in PAIRS}
        H={k:meet(m[k,l] for l in A) for k in A}
        for i,j in PAIRS:
            base=c+d[i]-2*N+sum(common(y[i,j]))
            costs=[e+sum(L[i,j])+sum(L[j,i])]
            for k in A:
                if k==i:continue
                # T,U,V,W have observation masks **,*j,i*,k*. Bound
                # 2T+U+V+W by grouping the same masses in two ways.
                joint=sum(min(min(r,l+h)+v,pc+h)
                          for r,l,h,v,pc in zip(m[k,j],L[i,j],H[k],L[j,i],P[i,j]))
                costs.append(d[k]+p-N+s[k]+joint)
            values[i,j].append(base+min(costs))
    return {ij:min(rows) for ij,rows in values.items()}

def allocate(cap,n):
    assert 0<=n<=sum(cap)
    row=[]
    for v in cap:
        a=min(n,v)
        row.append(a)
        n-=a
    assert n==0
    return tuple(row)

def complete(x,w):
    for i in w:x=inc(x,i)
    return x

def verify(data):
    x=tuple(data['base'])
    target=tuple(data['key'])
    assert (x,target)==((0,2,2,2,6),(0,1))
    v={}
    v[S,]=common(x)
    for a in A:v[a,]=residual(x,a)
    # Construct stopped answers at step 14. No hidden letter is used.
    t=data['theta']
    assert type(t) is int
    for a in ALL:
        def cap(k):
            state=inc(x,k)
            return common(state) if a==S else residual(state,a)
        v[S,a]=allocate(meet(cap(k) for k in A),t if a==S else sum(v[S,])-t)
        for k in A:v[k,a]=tuple(p-q for p,q in zip(cap(k),v[S,a]))
    # Step 15, after at least one of the two previous letters was hidden.
    z={}
    for i,j,a,y,n in data['partial']:
        assert (i in ALL and j in ALL and S in (i,j) and a in ALL and y in Y and
                type(n) is int and n>0 and (i,j,a,y) not in z)
        z[i,j,a,y]=n
    for i,j,a in product(ALL,repeat=3):
        if S in (i,j):v[i,j,a]=tuple(z.get((i,j,a,y),0) for y in Y)
    moves={}
    for y,n in data['drops']:
        assert y in Y and y not in moves and type(n) is int and n>0
        moves[y]=n
    assert sum(moves.values())==2649
    for i,j in PAIRS:
        p=complete(x,(i,j))
        for a in ALL:
            cap=common(p) if a==S else residual(p,a)
            e=(-1 if a==S else 1) if (i,j)==target else 0
            v[i,j,a]=tuple(cap[y]+e*moves.get(y,0)-v[S,S,a][y]-v[S,j,a][y]-v[i,S,a][y] for y in Y)
    # Directly check legality and the observable law for every terminal word.
    assert len(v)==6+36+216
    assert all(len(q)==126 and min(q)>=0 for q in v.values())
    stops=0
    for n in range(3):
        for h in product(ALL,repeat=n):
            mass=sum(v[h]) if h else N
            for a in A:assert sum(v[h+(S,)])+sum(v[h+(a,)])==mass,('balance',h,a)
        for w in product(A,repeat=n):
            hs=list(product(*[(S,k) for k in w]))
            p=complete(x,w)
            saved=tuple(sum(v[h+(S,)][y] for h in hs) for y in Y)
            req=common(p)
            assert all(i<=j for i,j in zip(saved,req))
            assert sum(req)-sum(saved)==2649*(w==target)
            for a in A:
                paid=tuple(sum(v[h+(a,)][y] for h in hs) for y in Y)
                assert tuple(i+j for i,j in zip(saved,paid))==law(inc(p,a))
                stops+=1
    assert stops==155
    # A previous skip cannot lead to this particular optimal table.
    # Split the skip at 12 by the first later skip (13, then 14, or neither).
    assert sum(v[0,1,S])==0
    evidence=[]
    for b in (1,2,3,4):
        z=tuple(n-(j==b) for j,n in enumerate(x))
        choices=[inc(z,r) for r in A]
        one=sum(meet(common(p) for p in choices))
        two=sum(meet([v[0,S]]+[common(inc(p,0)) for p in choices]))
        three=min(sum(meet([v[0,1,a]]+
                      [residual(complete(p,(0,1)),a) for r,p in enumerate(choices) if r!=b]))
                  for a in A)
        assert 12*(one+two+three)<7*N
        evidence.append((one,two,three))
    assert evidence==[(6468,3042,570),(6468,3042,786),(6468,3042,798),(6468,3114,768)]
    return stops,evidence

def main():
    data=[(n,x,t) for x in hist(12) if tuple(sorted(x))==x for t,n in bound(x).items()]
    assert len(data)==1175 and min(data)[0]>=0
    b=max(data)[0]
    critical=sorted((x,t) for n,x,t in data if n==b)
    assert b==2649 and critical==[((0,2,2,2,6),(0,j)) for j in (1,2,3)]
    print('PASS 47 starts, 1175 ordered pairs, 5 next letters, 126 answers')
    print('upper',b,N,Q(b,N),'extremizers',critical)
    obj=json.loads((HERE/'three-step.json').read_text())
    stops,evidence=verify(obj)
    print('PASS this table alone fails at step 12',evidence,'required',Q(7*N,12))
    print('PASS local attainment after 12 known inputs, 258 transcripts and',stops,'stops')
    obj['partial'][0][-1]+=1
    try:verify(obj)
    except AssertionError:print('REJECT changed partial mass')
    else:raise ArithmeticError('mutation accepted')
    print('PASS 883/6006 for the three-step problem with the known start.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    main()
