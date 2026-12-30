"""Reduce the last-step relaxation by permutation of the four ordinary symbols."""
from itertools import permutations
from collections import Counter,defaultdict
from fractions import Fraction as Q
import runpy,sys,json
from pathlib import Path
here=Path(__file__).resolve().parent
def read(mode):
    source='relax.py' if mode=='fixed' else ('relax_bare.py' if mode=='bare' else 'relax_wider.py')
    module=runpy.run_path(str(here/source))
    env=module['env']
    doc=env['src']['simple']('machine179')
    lp,peak,go,offset,costs=module['formulate'](doc,*(() if mode=='fixed' else (mode,)))
    return module,doc,lp,peak,go,offset,costs
def state_maps(doc,env):
    support=[[] for _ in doc['layers'][1]]
    for w,row in env['src']['first'](doc):
        for i,v in row.items():support[i].append((w,v))
    inv={tuple(sorted(s)):i for i,s in enumerate(support)}
    assert len(inv)==len(support)==179
    for p in permutations(range(1,5)):
        u=(0,)+p
        def rep(w):return tuple(sorted(u[g] for g in w[:5]))+(u[w[5]],)
        a=[inv[tuple(sorted((rep(w),q) for w,q in col))] for col in support]
        assert len(set(a))==179
        yield u,a
def quotient(doc,env,lp,peak,go,validate=False):
    remap={v:i for i,v in enumerate(lp.var)}
    assert len(remap)==len(lp.var)
    q=env['Linear']()
    old=[set() for _ in lp.var] if validate else None
    least=list(range(len(lp.var)))
    full=set()
    for b,r in zip(lp.bounds,lp.rows):
        full.add((b,tuple(sorted(r.items()))))
    for u,a in state_maps(doc,env):
        if not validate and u not in [(0,2,1,3,4),(0,1,3,2,4),(0,1,2,4,3)]: continue
        def alpha(t):return t if t<0 else u[t]
        def sortw(w):return tuple(sorted(u[k] for k in w))
        ymap={y:i for i,y in enumerate(env['Y'])}
        ys=[ymap[sortw(y)] for y in env['Y']]
        def image(k):
            if k[0]=='cost':return k
            if k[0]=='k':return ('k',a[k[1]])
            if k[0]=='y':return ('y',a[k[1]],(-1,ys[k[2][1]]))
            i,b,c,t=k
            return (a[i],alpha(b),alpha(c),sortw(t) if c==-2 else ys[t])
        mp=[remap[image(key)] for key in lp.var]
        assert sorted(mp)==list(range(len(mp)))
        if validate:
            for i,j in enumerate(mp):old[i].add(j)
        if u in [(0,2,1,3,4),(0,1,3,2,4),(0,1,2,4,3)]:
            assert all(go[i]==go[j] for i,j in enumerate(mp))
            assert all((b,tuple(sorted((mp[i],v) for i,v in r.items()))) in full for b,r in zip(lp.bounds,lp.rows))
            for i,j in enumerate(mp):
                x,y=i,j
                while x!=least[x]:x=least[x]
                while y!=least[y]:y=least[y]
                least[x]=least[y]=min(x,y)
    for i in range(len(least)):
        while least[least[i]]!=least[i]:least[i]=least[least[i]]
    if validate:
        assert [min(x) for x in old]==least
    take={}
    for s in sorted(set(least)):take[s]=q.new(lp.var[s])
    cv=[take[j] for j in least]
    def merge(r):
        r0=Counter()
        for k,t in r.items(): r0[cv[k]]+=t
        return {k:v for k,v in r0.items() if v}
    used=set()
    for (lo,hi),r in zip(lp.bounds,lp.rows):
        rr=merge(r)
        key=lo,hi,tuple(sorted(rr.items()))
        if key in used:continue
        used.add(key)
        q.add(hi,rr,lo)
    print('symmetry',len(lp.var),len(lp.rows),'to',len(q.var),len(q.rows))
    return q,cv[peak],merge(go),cv
def main():
    mode,tag=sys.argv[1:3]
    lib,doc,lp,peak,go,offset,costs=read(mode)
    q,j,obj,cv=quotient(doc,lib['env'],lp,peak,go)
    for name in ['peak','mean','both']:
        if name=='both':q.add(opt,{j:1},0)
        s,z=q.solve({j:1} if name=='peak' else obj,limits=35)
        if name=='peak':
            opt=Q(z).limit_denominator(100000)
            val=opt/336
        else:val=(Q(z).limit_denominator(100000)+offset)/(336*5**7)
        print(name,'raw',z,'price',val,'max',Q(s.col_value[j]/336).limit_denominator(100000))
        lib['record'](q,s,tag+name)
if __name__=='__main__':main()
