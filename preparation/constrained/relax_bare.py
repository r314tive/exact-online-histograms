"""Final-step optimization with the 6-letter state distribution fixed.

A state after b is allowed to be (i,skip) or (i,read,b). Each such state
has arbitrary output masses at c. Exact nonnegative constraints, in units
of 1/56 at middle states and 1/336 at input histories. HiGHS for search only.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy,sys,json
from collections import Counter,defaultdict
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'problem.py'))
A,Y,X=env['A'],env['Y'],env['X']
starts=env['inputs']
target=env['target']
pn={v:tuple((c,Y.index(tuple(sorted((*v,c))))) for c in A) for v in X}
def formulate(doc,middle_mode='bare'):
    problem=env['Linear']()
    _,middle,_=doc['layers']
    skip=[56*sum(map(Q,z['skip'].values())) for z in middle]
    by=starts(doc)
    allowed={}
    for (b,z,dist),r in by.items():
        supp=target(z)[0].keys()
        for i,v in dist:
            for a in (b,-1):
                if (i,a) not in allowed:allowed[i,a]=set(supp)
                else:allowed[i,a].intersection_update(supp)
    use={}
    # Allow all skip probabilities. In the skips model retain just the
    # aggregate skip answer law at b, relaxing the five rows for a read.
    prob={i:problem.new(('k',i)) for i in range(len(middle))}
    old={}
    for (b,z,dist),(w,n,low) in by.items():
        if b!=0:continue
        ww=tuple(sorted(w))
        old[ww,dist]={k:16*x for k,x in target(ww)[0].items() if k[0]==-1}
    if middle_mode=='skips':
        ok={}
        for (u,m),tgt in old.items():
            for i,_ in m:
                if i not in ok:ok[i]=set(tgt)
                else:ok[i].intersection_update(tgt)
        sy={(i,y):problem.new(('y',i,y)) for i in sorted(ok) for y in sorted(ok[i])}
        for i in sorted(ok):
            l={sy[i,y]:1 for y in sorted(ok[i])}
            l[prob[i]]=-1
            problem.add(0,l)
        for (u,m),tgt in old.items():
            for y,count in tgt.items():problem.add(count,{sy[i,y]:a for i,a in m if (i,y) in sy})
    else:
        for (u,m),tgt in old.items():problem.add(sum(tgt.values()),{prob[i]:a for i,a in m})
    for (i,b),supp in sorted(allowed.items()):
        mass=skip[i] if b<0 else 56-skip[i]
        use[i,b]={}
        # allow arbitrary middle skip probability
        row=[{} for c in A]
        def make(key,terms,pr):
            k=problem.new((i,b,*key))
            use[i,b][k]=(terms,pr)
            for tag in terms:
                for c in (A if tag[0]==-1 else [tag[0]]):row[c][k]=1
        for tag in sorted(supp):
            make(tag,(tag,),False)
        for v,terms in pn.items():
            if all(x in supp for x in terms):make((-2,v),terms,True)
        for r in row:
            r[prob[i]]=-1 if b<0 else 1
            problem.add(0 if b<0 else 56,r)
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
                    for tag in resp:rhs[tag][k]=mu
                    if pr:prep[k]=mu
        for tag,v in rhs.items():problem.add(6*values[tag],v)
        costs[w,b]=6*best,prep,n
        for k,r in prep.items():objective[k]-=r*n
        offset+=6*best*n
        # No use of the analytical pointwise envelope in this relaxation.
        problem.add(6*best,prep,0)
        problem.add(-6*best,{**{k:-r for k,r in prep.items()},maximum:-1},-float('inf'))
    return problem,maximum,objective,offset,costs
def record(lp,answer,name):
    with (here/(name+'.json')).open('x') as out:
        json.dump({'p':answer.col_value,'d':answer.row_dual},out,separators=(',',':'))
    for t,raw in [('p',answer.col_value),('d',answer.row_dual)]:
        print(t,'nnz',sum(abs(v)>1e-8 for v in raw),'denoms',Counter(Q(v).limit_denominator(10000).denominator for v in raw if abs(v)>1e-8).most_common(10))
def main():
    name,sig=sys.argv[1:3]
    doc=env['src']['simple'](name)
    lp,worst,go,offset,costs=formulate(doc,sys.argv[3] if len(sys.argv)>3 else 'skips')
    s,z=lp.solve({worst:1},limits=120)
    opt=Q(z).limit_denominator(100000)
    print('peak',z,opt/336,flush=True)
    record(lp,s,sig+'peak')
    s,z=lp.solve(go,limits=120)
    print('unconditional mean',z,(Q(z).limit_denominator(100000)+offset)/(336*5**7),'peak raw',s.col_value[worst],flush=True)
    record(lp,s,sig+'mean')
    lp.add(opt,{worst:1},0)
    s,z=lp.solve(go,limits=120)
    print('conditional mean',z,(Q(z).limit_denominator(100000)+offset)/(336*5**7),'peak raw',s.col_value[worst],flush=True)
    record(lp,s,sig+'both')
if __name__=='__main__':main()
