"""Rebuild all early and final history laws by binomial coefficients.
Reference at center, direct sparse differences on all sixteen corner machines.
"""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('lawcheck.py'))).items()if not k.startswith('__')})
V4=list(cwr(A,4))
@lru_cache(maxsize=512)
def target(old):
    def coeff(v):
        return math.prod(math.comb(old.count(i),v.count(i))for i in A)
    phi=min(coeff(U0[i])for i in A)
    res={(-1,y):t for y in Y if(t:=coeff(y)+phi*int(y==A))}
    for v in V4:
        b=coeff(v)
        if b:
            for c in A:
                x=b-phi*int(v==U0[c])
                if x:res[c,v]=x
    optimal=math.comb(len(old),4)-5*phi
    assert marginals(res)==[math.comb(len(old)+1,5)]*5
    return res,optimal
def joint(row):
    x=Counter()
    for (c,v),b in row.items():
        for j in (A if c==-2 else (c,)):x[j,v]+=b
    return Counter({j:t for j,t in x.items()if t})
def scaled_cost(w,b,p,q):
    reps=set(w)
    if len(reps)==5:
        j,=[a for a in A if w.count(a)==2]
        if j==0:return Q(68,3)if not b else Q(4)
        return Q(32 if w[-1]in(0,j)else 16,3)if b==j else Q()
    if len(reps)==4 and w.count(0)>=2:
        i,=set(I)-reps
        base0=8+q[i-1]if not b else Q(7,2)if b==i else Q(4)
        return Q(w.count(0),3)*(base0+4*p[i-1])
    return Q()
def early(t):
    x=decode(raw(t))
    d=joint(x)
    for c,rr in enumerate([t['next_skip'],*t['next_read']],-1):
        assert sum(map(Q,rr.values()))==sum(v for(j,y),v in d.items()if j==c)
    return x
m0=list(map(early,z))
m1=list(map(early,m))
def verify_early(old,row):
    den=math.comb(len(old)+1,5)
    want,opt=target(tuple(sorted(old)))
    assert mix((den,joint(row)))==want
    assert den*prep(row)==opt
baseJ={r:joint(x) for r,x in C.items()}
baseP={r:prep(x) for r,x in C.items()}
den=math.lcm(*(x.denominator for v in C.values()for x in v.values()))
def scale(x):
    y=int(x*den)
    assert Q(y,den)==x
    return y
intJ={r:{j:scale(x)for j,x in v.items()}for r,v in baseJ.items()}
history=[]
for pos,first in enumerate(Y):
    verify_early(first,m0[pos])
    copies=math.factorial(5)//math.prod(math.factorial(first.count(a0))for a0 in A)
    for c in A:
        w=(*first,c)
        mu=Counter()
        for d in (z[pos]['next_skip'],z[pos]['next_read'][c]):
            for s,x in d.items():mu[int(s)]+=Q(x)
        verify_early(w,mix(*[(x,m1[s])for s,x in mu.items()]))
        g=math.lcm(*(x.denominator for x in mu.values()))
        for b in A:
            tt=[((s,d),x) for s,x in mu.items()for d in (-1,b)if(s,d)in T]
            act=[(r,x)for r,x in tt if r in moving]
            want,opt=target(tuple(sorted((*w,b))))
            got=Counter()
            for r,x in tt:
                coeff=int(g*x)
                for j,v in intJ[r].items():got[j]+=coeff*v
            assert got=={k:den*g*v for k,v in want.items()}
            d=6*(opt-sum(x*baseP[r]for r,x in tt))
            assert d==scaled_cost(w,b,bar,bar)
            history.append((w,b,copies,act,d))
assert len(history)==3150 and sum(t[2]for t in history)==5**7
print('PASS binomial law and actual preparations at 126 + 630 early stops and 3150 center final representatives')
for a0,b0 in [(0,0),*product(I,repeat=2)]:
    p=unit(a0)if a0 else bar
    q=unit(b0)if b0 else bar
    H=corners[a0,b0]if a0 else C
    deltaJ={r:mix((1,joint(H[r])),(-1,baseJ[r]))for r in moving}
    deltaP={r:prep(H[r])-baseP[r]for r in moving}
    total=peak=Q()
    for w,b,copies,act,d in history:
        if act:
            assert not mix(*[(x,deltaJ[r])for r,x in act])
            d-=6*sum(x*deltaP[r]for r,x in act)
        assert d==scaled_cost(w,b,p,q)
        total+=d*copies
        peak=max(peak,d)
    assert total/(336*5**7)==Q(48,15625) and peak/336==Q(17,252)
    print('PASS p,q',a0,b0,'mean',total/(336*5**7),'peak',peak/336)
print('PASS center and all corners,',17*3150,'ordered representatives,',17*5**7,'histories with first-five permutation weights')
