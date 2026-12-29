"""Standard library verifier. Expand orbits by all permutations, use integer masses."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product, combinations, combinations_with_replacement
from functools import lru_cache
import gzip
import sys, json, math
from pathlib import Path

def demand(ok,why):
    if not ok: raise ValueError(why)

def verify(rec):
    c=tuple(rec['c'])
    m=len(c)
    k=sum(c)
    A=tuple(range(m))
    d=rec['d']
    demand(all(type(a) is int and a>=0 for a in c),'invalid initial counts')
    demand(type(rec['unit']) is int and type(d) is int,'non-integer scale or depth')
    entries=[(tuple(h),tuple(g),Fraction(v)) for h,g,v in rec['entries']]
    mult=math.lcm(*(v.denominator for _,_,v in entries))
    unit=rec['unit']*mult
    demand(unit>0,'nonpositive denominator')
    sym=[p+(-1,) for p in permutations(A) if tuple(c[i] for i in p)==c]
    data=defaultdict(dict)
    for h,g,v in entries:
        demand(0<len(h)<=d and -1 in h and set(h)<=set(A+(-1,)), 'invalid partial transcript')
        demand(len(g)==m and min(g)>=0 and sum(g)==k,'invalid answer')
        demand(v>0,'nonpositive entry')
        demand(all(type(z) is int for z in h+g),'invalid coordinate')
        mass=int(v*mult)
        for p in sym:
            t=tuple(p[a] for a in h)
            b=tuple(g[p.index(i)] for i in A)
            demand(data[t].setdefault(b,mass)==mass,'conflicting entries')

    @lru_cache(None)
    def law(n):
        positions=tuple(i for i in A for _ in range(n[i]))
        totals=Counter(tuple(subset.count(a) for a in A) for subset in combinations(positions,k))
        scale,left=divmod(unit,sum(totals.values()))
        demand(not left,'missing probability denominator')
        return {g:scale*r for g,r in totals.items()}

    f={():unit}
    loss={():0}
    seen=0
    for j in range(1,d+1):
        for parent in product(A,repeat=j-1):
            children=[parent+(a,) for a in A]
            targets=[law(tuple(c[i]+w.count(i) for i in A)) for w in children]
            common=sum(min(t.get(g,0) for t in targets) for g in targets[0])
            for w,target in zip(children,targets):
                seen+=1
                residual=target.copy()
                read=0
                for h in product(*((a,-1) for a in w)):
                    if h==w:continue
                    o=data[h]
                    f[h]=sum(o.values())
                    for g,v in o.items():
                        residual[g]=residual.get(g,0)-v
                    if h[-1]!=-1:read+=f[h]
                demand(min(residual.values())>=0,'negative full-read remainder')
                f[w]=sum(residual.values())
                excess=read+f[w]+common-unit
                demand(excess>=0,'below one-step bound')
                loss[w]=loss[parent]+excess
    for h,old in f.items():
        if len(h)<d:
            for a in A:
                demand(f[h+(-1,)]+f[h+(a,)]==old,'flow fails')
    demand(len(f)==sum((m+1)**j for j in range(d+1)),'incomplete transcript tree')
    optimum=Fraction(max(loss.values()),unit)
    demand(optimum==Fraction(rec.get('value','0')),'excess mismatch')
    print(''.join(map(str,c)),k+d,seen,len(f),len(entries),optimum,sep='\t',flush=True)
    return c,d,optimum

def run(files):
    print('counts\tD\tsuffixes\ttranscripts\tentries_nonzero\texcess')
    for f in files:
        verify(json.loads(gzip.decompress(Path(f).read_bytes())))

if __name__=='__main__':
    if len(sys.argv)>1:run(sys.argv[1:])
    else:
        print('counts\tD\tsuffixes\ttranscripts\tentries_nonzero\texcess')
        need={tuple(reversed(p)) for p in combinations_with_replacement(range(6),5) if sum(p)==5}
        for f in sorted(Path(__file__).parent.glob('zero-10-*.json.gz')):
            c,d,val=verify(json.loads(gzip.decompress(f.read_bytes())))
            demand(d==5 and val==0,'wrong target')
            need.remove(c)
        demand(not need,'missing start')
