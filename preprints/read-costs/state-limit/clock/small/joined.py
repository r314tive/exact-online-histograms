"""Replace an ordinary one-hole row in the first layer by splitting the triple's three identical copies."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from mix import f,Q,H,S,O,R,Counter,reduce,and_,joint
from functools import lru_cache
import pair
make=pair.kernels
def kernels(k):
    first,second,final=make(k)
    def fst(h,a):
        stop,dst = first(h,a)
        if h.count(0)==1 and h[a]==2:
            dst=Counter()
            for (act,t),m in stop.items():
                if act==S: x=(H,h,None)
                elif t==h:x=('J',h)
                else:x=(O,t)
                dst[act,x]+=m
        fixed=Counter()
        for (act,t),m in dst.items():
            if t[0]==O and t[1].count(0)==1:
                fixed[act,(H,t[1],None)]+=m/3
                fixed[act,('J',t[1])]+=2*m/3
            else:
                fixed[act,t]+=m
        return stop,fixed
    @lru_cache(None)
    def triple(h):
        d=[]
        ans=[]
        for b in range(k):
            stop,ordlaw=second((O,h),b)
            p,skip=second((H,h,None),b)
            assert p==stop
            ans.append(stop)
            row=f.mult(joint(ordlaw),3)
            row.subtract(joint(skip))
            assert min(row.values())>=0 and row.total()==2
            d.append(f.mult(row,Q(1,2)))
        cap=reduce(and_,d)
        s=Q(2,k+2)
        assert cap.total()>=s
        jointskip=f.mult(cap,s/cap.total())
        def res(row):
            dest=Counter({(S,t):m for t,m in jointskip.items()})
            dest.update({(R,t):m for t,m in (row-jointskip).items()})
            assert dest.total()==1
            return dest
        return [(p,res(row)) for p,row in zip(ans,d)]
    def sec(t,b):
        if t[0]=='J':return triple(t[1])[b]
        return second(t,b)
    return fst,sec,final
