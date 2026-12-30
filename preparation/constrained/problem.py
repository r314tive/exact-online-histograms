"""Reoptimize the last two transitions for a frozen JSON prefix and last alphabet.
Discovery only. Acceptance always by separate exact checks on the emitted JSON."""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from pathlib import Path
from math import comb,prod,factorial
from itertools import combinations_with_replacement
import json,sys,runpy,time
start=time.monotonic()
here=Path(__file__).resolve().parent
src=runpy.run_path(str(here.parent/'exact'/'reached.py'))
A=range(5)
Y=list(combinations_with_replacement(A,5))
U=[tuple(x for x in A if x!=g) for g in A]
X=list(combinations_with_replacement(A,4))
@cache
def target(word):
    # All unnormalized outcomes, total 56 on each letter (skip row shared)
    z=[word.count(i) for i in A]
    def coef(h):
        return prod(comb(m,h.count(i)) for i,m in enumerate(z))
    p={w:coef(w) for w in X}
    f=min(p[x] for x in U)
    row=Counter()
    for i,y in enumerate(Y):
        c=coef(y)+f*int(y==tuple(A))
        if c:row[-1,i]=c
    best=0
    for v,n in p.items():
        if not n:continue
        best+=n-(f if v in U else 0)
        for c in A:
            m=n-(f if v==U[c] else 0)
            if m:row[c,Y.index(tuple(sorted((*v,c))))]=m
    return row,best

def components(row):
    dct={(-1,int(k)):Q(v) for k,v in row['skip'].items()}
    common=None
    for c,r in enumerate(row['read']):
        old=Counter()
        for t,x in r.items():
            t=int(t)
            v=list(Y[t]);v.remove(c)
            old[tuple(v)]=dct[c,t]=Q(x)
        common=old if common is None else common & old
    return dct,common.total()

def inputs(doc):
    by={}
    for w,q in src['first'](doc):
        z=tuple(sorted(w))
        m=tuple(sorted((i,6*a) for i,a in q.items() if a))
        for b in A:
            n=factorial(5)//prod(factorial(w[:5].count(i)) for i in A)
            key=b,tuple(sorted((*w,b))),m
            if key not in by:by[key]=[w,0,0]
            by[key][1]+=n
            by[key][2]=max(by[key][2],src['low'](w,b))
    assert sum(r[1] for r in by.values())==5**7
    return by

class Linear:
    def __init__(self):
        self.var=[]
        self.rows=[]
        self.bounds=[]
    def new(self,key):
        self.var.append(key)
        return len(self.var)-1
    def add(self,rhs,vec,lo=None):
        if not vec:
            assert (rhs if lo is None else lo)<=0<=rhs
            return
        self.rows.append(vec)
        self.bounds.append((rhs if lo is None else lo,rhs))
    def solve(self,c,limits=50):
        import highspy as hi
        import numpy as np
        h=hi.Highs()
        h.setOptionValue('output_flag',True)
        h.setOptionValue('threads',1)
        h.setOptionValue('time_limit',limits)
        h.setOptionValue('solver','simplex')
        h.setOptionValue('primal_feasibility_tolerance',1e-8)
        h.setOptionValue('dual_feasibility_tolerance',1e-8)
        n=len(self.var)
        h.addVars(n,np.zeros(n),np.full(n,hi.kHighsInf))
        h.changeColsCost(n,np.arange(n,dtype=np.int32),np.array([float(c.get(i,0)) for i in range(n)]))
        low,high=zip(*self.bounds)
        ists=[0];cols=[];coeff=[]
        for row in self.rows:
            for j,y in row.items():
                if y:cols.append(j);coeff.append(float(y))
            ists.append(len(cols))
        print('model',len(self.rows),len(self.var),len(cols),'elapsed',round(time.monotonic()-start,1))
        err=h.addRows(len(low),np.array(low,dtype=float),np.array(high,dtype=float),len(cols),
                np.array(ists,dtype=np.int32),np.array(cols,dtype=np.int32),np.array(coeff))
        assert err==hi.HighsStatus.kOk
        h.run()
        print('result',h.modelStatusToString(h.getModelStatus()),h.getObjectiveValue(),'elapsed',time.monotonic()-start)
        assert h.getModelStatus()==hi.HighsModelStatus.kOptimal
        return h.getSolution(),h.getObjectiveValue()

def formulate(doc):
    problem=Linear()
    _,middle,last=doc['layers']
    skip=[56*sum(map(Q,z['skip'].values())) for z in middle]
    tabs=[components(z) for z in last]
    by=inputs(doc)
    allowed={}
    for (b,z,dist),r in by.items():
        supp=target(z)[0].keys()
        for i,v in dist:
            for a in (b,-1):
                if (i,a) not in allowed:allowed[i,a]=set(supp)
                else:allowed[i,a].intersection_update(supp)
    use={}
    for (i,b),supp in sorted(allowed.items()):
        mass=skip[i] if b<0 else 56-skip[i]
        use[i,b]={}
        if not mass:continue
        row={}
        for j,(resp,pr) in enumerate(tabs):
            if resp.keys()<=supp:
                k=problem.new((i,b,j))
                use[i,b][k]=(resp,pr)
                row[k]=1
        problem.add(mass,row)
    maximum=problem.new(('cost',))
    objective=Counter()
    offset=0
    costs={}
    for (b,z,dist),(w,n,low) in by.items():
        values,best=target(z)
        rhs={tag:{} for tag in values}
        prep={}
        for i,mu in dist:
            for a in (-1,b):
                for k,(resp,pr) in use[i,a].items():
                    for tag,v in resp.items():rhs[tag][k]=mu*v
                    if pr:prep[k]=mu*pr
        seen=set()
        for tag,v in rhs.items():
            eq=(tuple(v.items()),values[tag])
            if eq not in seen:
                problem.add(6*values[tag],v)
                seen.add(eq)
        costs[w,b]=6*best,prep,n
        for k,r in prep.items():objective[k]-=r*n
        offset+=6*best*n
        # Maximize preparation subject to the known upper bound.
        problem.add(6*best-Q(16*low,3),prep,0)
        problem.add(-6*best,{**{k:-r for k,r in prep.items()},maximum:-1},-float("inf"))
    print('inputs',len(by),'offset',offset)
    return problem,maximum,objective,offset,costs
def snapshot(doc,lp,answer,go,worst,filename):
    v=answer.col_value
    print('largest raw loss',v[worst], 'scaled',Q(v[worst]/336).limit_denominator(10000))
    objectives=[]
    for digits in [100,10000,10000000]:
        sol=[Q(x).limit_denominator(digits) if abs(x)>1e-10 else Q(0) for x in v]
        errors=[]
        for i,((lo,hi0),row) in enumerate(zip(lp.bounds,lp.rows)):
            total=sum(x*sol[k] for k,x in row.items())
            if not (lo<=total<=hi0):errors.append((i,total,lo,hi0))
        print('rational rounding',digits,'bad constraints',len(errors),'first',errors[:2],
            'denominators',Counter(x.denominator for x in sol if x).most_common(10))
        if not errors and min(sol)>=0:break
    raw=dict(names=lp.var,primals=v,rows=answer.row_dual,cols=answer.col_dual)
    with (here/(filename+'-lp.json')).open('x') as out:json.dump(raw,out,separators=(',',':'))
    if errors or min(sol)<0:return False
    for row in doc['layers'][1]:
        row['next_skip']={}
        row['next_read']=[{} for _ in A]
    for key,mass in zip(lp.var,sol):
        if not mass or key==('cost',) or key[0]=='dev':continue
        i,b,j=key
        layer=doc['layers'][1][i]
        dest=layer['next_skip'] if b<0 else layer['next_read'][b]
        dest[str(j)]=str(mass/56)
    with (here/(filename+'.json')).open('x') as out:json.dump(doc,out,separators=(',',':'),sort_keys=True)
    return True
def main():
    name,sig=sys.argv[1:3]
    doc=src['simple'](name)
    lp,worst,go,offset,costs=formulate(doc)
    ans,z=lp.solve({worst:1})
    opt=Q(z).limit_denominator(100000)
    print('minimax approx',opt,'prob',opt/336,'target',Q(2,63))
    snapshot(doc,lp,ans,go,worst,sig+'peak')
    lp.add(opt,{worst:1},0)
    ans,z=lp.solve(go)
    print('average',float((offset+z)/(336*5**7)),'lower',float(Q(64,109375)))
    snapshot(doc,lp,ans,go,worst,sig+'mean')
if __name__=='__main__':main()
