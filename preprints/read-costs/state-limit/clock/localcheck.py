"""Check the local row identities behind the examples, using only exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import permutations
from operator import and_
from pathlib import Path
import runpy

def verify(name):
    ns=runpy.run_path(str(Path(__file__).with_name(name+'.py')))
    I=ns['I']
    H=ns['H']
    u=ns['u']
    enter=ns['enter']
    stop=ns['stop']
    packed=ns['packed']
    last=ns['last']
    h=ns['h']
    levels=[set(),set()]
    common={}
    for q in H:
        skip=[]
        for a in I:
            s,r=enter(q,a)
            assert all(v>=0 for v in [*s.values(),*r.values()])
            assert s.total()==1+(q==u) and s.total()+r.total()==6
            skip.append(s)
            levels[0].update(s+r)
        assert all(r==skip[0] for r in skip)
    for x in sorted(levels[0]):
        ds=[packed(x,b) for b in I]
        assert all(d.total()==1 and min(d.values())>=0 for d in ds)
        cap=reduce(and_,ds)
        sk,rd=stop(x,0)
        quota=Q(sk.total(),sk.total()+rd.total())
        assert cap.total()>=quota
        common[x]=(cap,quota)
        for d in ds:levels[1].update(d)
    for x in sorted(levels[1]):
        rs=[last(x,c) for c in I]
        skips=[{y:Q(v,s.total()+r.total()) for y,v in s.items()} for s,r in rs]
        assert all(s==skips[0] for s in skips)
        assert all(min([*s.values(),*r.values()])>=0 for s,r in rs)
    def mix(q,b):
        out=Counter()
        for x,w in q.items():out.update({t:v*w for t,v in packed(x,b).items()})
        return out
    def phys(q,c):
        out=Counter()
        for state,w in q.items():
            s,r=last(state,c)
            n=s.total()+r.total()
            for flag,obs in [('s',s),('r',r)]:
                out.update({(flag,t):Q(v*w,n) for t,v in obs.items()})
        return out
    def nominal(i,j,b,c):
        y=h(i,j)
        raw=ns['ordinary'](y,b)
        return phys(ns['pack'](raw),c) if name=='machine179' else None
    if name=='machine179':
        # Replacing two D rows by A,V,X components is an equality
        # of final physical probabilities, with all earlier decisions summed.
        for i,j in permutations(I,2):
            q=Counter({('A',i,j):56 if j else 41,('V',i,j):41 if j else 46})
            for t in I:
                if t not in (i,j):q['X',i,t]+=5
            if j==0:q['X',i,i]+=10
            assert q.total()==112
            for b in I:
                left=mix(q,b)
                for c in I:
                    right=nominal(i,j,b,c)
                    assert phys(left,c)==Counter({t:2*v for t,v in right.items()}),(i,j,b,c)
            if j==0:
                cap,quota=common['A',i,j]
                assert cap.total()==quota==Q(16,41)
                assert cap['K',i]==Q(2,41)
        print('500 local cancellation identities passed')
    print(name,'number of reachable states',list(map(len,levels)))
    for layer in levels:print(dict(sorted(Counter(t[0] for t in layer).items())))
    print('Tight common skip quotas',dict(sorted(Counter(t[0] for t,(cap,v) in common.items() if v==cap.total()).items())))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for s in ('machine179','weighted181','single181'):verify(s)
