"""Independent exact end-to-end law checks and an analytic orientation simplification."""
from pathlib import Path
import runpy
globals().update((k,v) for k,v in runpy.run_path(str(Path(__file__).with_name('laws.py'))).items() if not k.startswith('__'))
from functools import lru_cache
from math import comb
@lru_cache(None)
def target(w):
    # Uniform subset law, derived by explicit enumeration of positions.
    return {y:Q(z,comb(len(w),5)) for y,z in Counter(pairs(w,5)).items()}
@lru_cache(None)
def forces(w):
    outputs=[target(word(*w,c)) for c in A]
    s=clean({y:min(r.get(y,0) for r in outputs) for y in outputs[0]})
    read=[combine(((1,r),(-1,s))) for r in outputs]
    # The old part is fixed by removing the last occurrence of c.
    assert all(c in y for c,r in enumerate(read) for y in r)
    return s,read
@lru_cache(None)
def fullprep(w):
    s,read=forces(w)
    return sum(min(read[c].get(word(*v,c),0) for c in A) for v in X)
def direct(w,row):
    s,read=forces(w)
    assert at(row,-1)==s
    for c in A:assert outputs(row,c)==target(word(*w,c))
def firsttwo():
    for w,d in enumerate(first):
        ds=decomp(parse_label(d))
        assert checklaw(ds)==1
        direct(Y[w],ds)
    dl={i:decomp(parse_label(x)) for i,x in enumerate(middle)}
    for i,x in dl.items():
        assert checklaw(x)==1
        assert sum(at(x,-1).values())==1-r[i]
    for (w,k),m in B.items():direct(word(*Y[w],k),linear(m,dl))
    print('PASS stops 6 and 7 for 126 and 630 descriptions including minimum skip laws')
def histories():
    grouped=defaultdict(int)
    coeff=Counter()
    for (w,k),m in B.items():
        a={i:m.get(s[i],0)/alpha for i in I}
        b={i:m.get(s[i]+1,0)/beta for i in I}
        diff=tuple(a[i]-b[i] for i in I)
        coeff[diff]+=1
        assert len(set(diff))==1
        count=120//prod(factorial(Y[w].count(t)) for t in A)
        for t in A:
            before=word(*Y[w],k)
            d={z:q for i,q in m.items() for z in [(i,-1),(i,t)] if L[z]}
            assert sum(linear(d,L).values())==1
            grouped[before,t,tuple(sorted(d.items()))]+=count
    print('PASS multiplier differences',coeff)
    print('grouping by past, b and branch law',len(grouped),'multiplicity sum',sum(grouped.values()))
    assert sum(grouped.values())==5**7
    return grouped
def analyze(groups):
    # Independent aggregation at the center and along eight vertex directions.
    dif={}
    for j in range(8):
        rows={l:decomp(both(base[l],{k:a[j] for k,a in incr[l].items()})) for l in labels}
        dif[j]={l:combine(((1,rows[l]),(-1,central[l]))) for l in labels if rows[l]!=central[l]}
        assert all(checklaw(x)==1 for x in rows.values())
    assert all(both(central[l],dif[i].get(l,{}),dif[j+4].get(l,{}))==vertex(l,i+1,j+1) for i in range(4) for j in range(4) for l in labels)
    counts=Counter()
    for (w,t,d),n in groups.items():
        before=word(*w,t)
        weights=linear(dict(d),L)
        row=linear(weights,central)
        assert mass(row)==1
        direct(before,row)
        deficit=fullprep(before)-sum(at(row,-2).values())
        assert deficit>=0
        counts[-1]+=deficit*n
        special=len(set(w))==4 and w.count(0) in (2,3)
        if special:
            i,=set(I)-set(w)
            basecost=8+1+Q(1,4) if t==0 else Q(7,2)+1 if t==i else 5
            assert deficit*336==Q(w.count(0),3)*basecost
        for j in range(8):
            delta=combine((q,dif[j][l]) for l,q in weights.items() if l in dif[j])
            if delta:
                assert not at(delta,-1)
                assert all(not outputs(delta,c) for c in A)
            change=-sum(at(delta,-2).values())
            if special:
                z=(Q((j%4)+1==i)-Q(1,4))
                assert change*336==Q(w.count(0),3)*z*(4 if j<4 else int(t==0))
            else:assert change==0
            counts[j]+=change*n
    assert counts[-1]/5**7==Q(48,15625) and all(counts[j]==0 for j in range(8))
    print('PASS stop 8, minimum skip, prescribed profile dependence and mean',counts[-1]/5**7,'over',sum(groups.values()),'histories')
def smaller():
    for name in ('one186','staticStar185','staticPath185'):
        axis=file('unrestricted/refute180/step186/'+name+'-axes.json')
        slopes=Counter()
        for i,j in pairs(range(4),2):
            for c in A:
                tab=defaultdict(Counter)
                for tag,l,r0,y,*inc in axis:
                    assert len(inc)==8
                    v=Q(inc[i+4])-Q(inc[j+4])
                    assert tag==1 or not v
                    if v and r0 in (-1,c):tab[l][y]+=v
                for l,d in tab.items():
                    assert sum(d.values())==0
                    slopes[l]=max(slopes[l],Q(sum(map(abs,d.values())),2))
        assert len(slopes)==8 and max(slopes.values())<=Q(6,25)
        print('PASS',name,'max q ratio',max(slopes.values()))
if __name__=='__main__':
    firsttwo();smaller();analyze(histories())
