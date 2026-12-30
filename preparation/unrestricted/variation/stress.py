"""Independent decision cross-check on ordered and unordered finite tests."""
from pathlib import Path
from collections import Counter
import runpy,sys,random,hashlib
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'test_envelope.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('_')})
pair=runpy.run_path(str(here/'pair'/'price.py'))['solution']
def grid(n):
    for i in range(n+1):
        for j in range(n-i+1):
            for k in range(n-i-j+1):
                yield tuple(Q(x,n) for x in (i,j,k,n-i-j-k))
def cost(P,exec_lp=True,rot=False):
    items=[(p,bar if not rot else unit(1+j%4)) for j,p in enumerate(P)]
    added=8 if rot and len(P)>1 else 0
    doc=certificate(items)
    full,family=check(items,doc)
    val=doc['p']['price']
    assert val+added==full
    if len(P)==2:
        expected,_=pair(*(dict(zip(I,p)) for p in P))
        assert val==expected,(P,expected,val)
    if exec_lp:
        marks=summary(P)
        cheap=[]
        if easy(*marks)[0]!=0:
            for h in I:
                keys,names,A=system(*marks,I,(h,))
                sol,negative=feasible(len(keys),A)
                if sol is not None:
                    a=[orient(p,*unroll(I,keys,sol,(h,))) for p in P]
                    active,good=check_family(P,a)
                    assert active==set(rest(h)) and good==set(I)
                    cheap.append(h)
                u,v,w=marks
                predicted=(w[h]+u[h]==8 and 2*(8-sum(u.values()))+u[h]<=8
                           and min(u[j]+w[j] for j in I)>=5)
                assert predicted==(sol is not None),(P,h,marks)
            assert bool(cheap)==(val==6)
    return val
def main():
    random.seed(6753)
    for expected,P in triples():
        assert cost(P,True,True)==expected
        assert cost(P+[bar],False)==expected
        assert cost(P[::-1],False)==expected
        for L in choose(P,2):assert cost(L)==8
    for p in (bar,unit(1),profile('2305')):
        for P in ([p],[p,p]):assert cost(P,True,True)==0
    P=large()
    assert cost(P)==12
    assert cost(P+[bar],False)==12
    for j in range(len(P)):
        W=P[:j]+P[j+1:]+[bar]
        assert cost(W,False)==11
    print('PASS 8 triples, 24 pairs, repetitions, 13 essential points and one extra q',flush=True)
    for m in (8,16,24):
        for r in range(m+1):
            P=[(Q(i,m),Q(m-i,m),Q(0),Q(0)) for i in range(r+1)]
            expected=0 if r==0 else 6 if 8*r<=3*m else 8 if 4*r<=3*m else 11 if 8*r<=7*m else 12
            assert cost(P,True)==expected
    print('PASS all edge cutoffs, three subdivisions',flush=True)
    heavy='--long' in sys.argv
    for n in ([2,3,4,5,6,8] if heavy else [3]):
        totals=Counter()
        for j,P in enumerate(choose(grid(n),2)):
            totals[cost(P,(j % 151==0),j%2)]+=1
        print('PASS denominator',n,'pairs',sum(totals.values()),dict(totals),flush=True)
    for size in ([2,3,5,9,17] if heavy else [2,3,8]):
        totals=Counter()
        for j in range(96 if heavy else 5):
            n=random.randint(7,53)
            P=[profile([random.randint(0,n) for i in I]) for r in range(size)]
            val=cost(P,j%17==0,True)
            totals[val]+=1
            center=tuple(v/size for v in map(sum,zip(*P)))
            assert cost(P+[center],False)==val
            if j%7==0:
                perm=list(I);random.shuffle(perm)
                assert cost([tuple(p[i-1] for i in perm) for p in P],False)==val
        print('PASS random size',size,'prices',dict(totals),flush=True)
if __name__=='__main__':main()
