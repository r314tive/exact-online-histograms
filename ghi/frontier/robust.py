"""Lift the four-step dual prices to machines that may overread anywhere.

Distribute any positive coefficient from a formerly absent read answer
over ordinary zero-price-capacity rows. All multipliers are exact fractions.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fourcheck import *
from collections import defaultdict

def lift(offer):
    x,t=tuple(offer['x']),tuple(offer['t'])
    s=offer['scale']
    n=len(t)
    D=decoded(offer['dual'])
    def v(k,*args):return D.get((k,*args),0)
    top=defaultdict(Q)
    tables={}
    for m in range(1,n+1):
        for w in product(A,repeat=m):
            p=add(x,w)
            tables[w]={a:demand(p,a) for a in T}
    def inspect(changes):
        amount=0
        for m in range(1,n+1):
            for h in product(T,repeat=m):
                if S not in h:continue
                W=list(compatible(h))
                for a in A:
                    b=v('pay' if m<n else 'balance',*h,a)
                    if b<=0:continue
                    rows=[law(add(x,w+(a,))) for w in W]
                    for y,k in enumerate(map(min,zip(*rows))):
                        if k==0:continue
                        if changes:
                            # Every physically possible read answer is now tested.
                            val=b+sum(v('law',*w,a,y)-top.get((w,a,y),0) for w in W)
                            assert val<=0,('uncovered',h,a,y,val)
                            continue
                        q=b+sum(v('law',*w,a,y) for w in W)
                        if q<=0:continue
                        J=[w for w in W if w!=t and tables[w][a][y]==0 and
                           (m<n or -sum(v('law',*w,c,y) for c in A)<s)]
                        assert J,('no slack price',h,a,y)
                        change=Q(q,len(J))
                        for w in J:
                            top[w,a,y]=max(top[w,a,y],change)
                        amount+=1
        return amount
    uncovered=inspect(False)
    assert all(w!=t and tables[w][a][y]==0 and val>0 for (w,a,y),val in top.items())
    inspect(True)
    # e(w) is the removed skip mass. Earlier rows also have a skip-total equation.
    earlier=Q(v('skip'),s)
    terminal=None
    for w in tables:
        if w==t:continue
        for y in Y:
            if not tables[w][S][y]:continue
            val=v('skip',*w)+v('law',*w,S,y)-sum(v('law',*w,a,y)-top.get((w,a,y),0) for a in A)
            if len(w)==n:
                terminal=max(terminal or Q(),Q(val,s))
            else:
                earlier=max(earlier,Q(val,s))
    assert earlier<=2 and terminal<=1
    return uncovered,len(top),earlier,terminal

def main():
    data=load(HERE/'four-step.json')
    earlier=terminal=Q(0)
    changed=price=0
    for offer in data['prices']:
        x,t,u,cols=validate(offer)
        hits,entries,a,b=lift(offer)
        print('PASS',''.join(map(str,x)),''.join(map(str,t)),u,'repairs',hits,entries,'slopes',a,b)
        if u==Q(7237,50050):
            assert b<=Q(17,20)
        earlier=max(earlier,a)
        terminal=max(terminal,b)
        changed+=hits
        price+=entries
    print('PASS',len(data['prices']),'tables, nonpositive repaired columns',changed,
          'price edits',price,'maximum slopes',earlier,terminal)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    main()
