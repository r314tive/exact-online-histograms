"""Black-box and reconstruction checks for finite transition families."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from itertools import product,combinations
import runpy, json
if not __debug__: raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'prices.py'))
table,problem,price,width,implement,serialize,single,mass,M,X,I,profiles=(
    env[n] for n in 'table problem price width implement serialize single mass M X I profiles'.split())
verify=runpy.run_path(str(here.parent/'test_family.py'))['section']['verify']
u=lambda h:tuple(F(int(i==h)) for i in I)
bar=(F(1,4),)*4
vertices=[(u(h),u(j)) for h in I for j in I]
counts=Counter()
def check(name,inputs,expected,inspect=()):
    rows=[table(*case) for case in inputs]
    s=problem(rows)
    costs=price(s)['costs']
    print('TEST',name,price(s))
    assert costs==expected
    for r,n in enumerate(expected):
        assert width(s,r)==n
        machines,change=implement(rows,s,r)
        assert len(change)<=r
        if r in inspect:
            for (p,q),(t,l) in zip(inputs,machines,strict=True):
                blob=serialize(t,l)
                verify(blob,p,q,n)
                counts['redecoded']+=1
        counts[n]+=len(machines)
    return rows,s

def tv(a,b):
    w=sum(a.values())
    assert w>0 and w==sum(b.values())
    return sum(abs(a.get(k,0)-b.get(k,0)) for k in set(a)|set(b))/(2*w)

def jump(name,inputs,want):
    rows,s=check(name,inputs,[195,194,193,192,191,191,190],(6,))
    assert s['D']>0 and len(s['d'])==4 and not s['triple']
    h,(T,L,B)=rows[1]
    assert s['band'][1][1]==s['D']
    t1,l1=single(h,T,L,B,s,False)
    t2,l2=single(h,T,L,B,s,True)
    for t,l in [(t1,l1),(t2,l2)]:
        assert len(l)==190 and env['expand'](t,l)==B
        assert all(mass(z)==1 for z in l.values())
        serialize(t,l)
    cross={k:tv(t1[k],t2[k]) for k in t1 if t1[k]!=t2[k]}
    assert cross=={M[i]:want for i in (s['a'],s['t'])},cross
    assert (4+max(s['W'],2*s['D']))/48==want
    print('PASS TV',name,str(want),sorted(cross))

def main():
    edge=profiles(json.loads((here/'edge.json').read_bytes()))
    short=[195,194,193,192,191,191,190]
    long=[195,194,193,192,191,191,191,190]
    check('one profile',[edge[0]],[190],(0,))
    check('two corners',[edge[0],edge[-1]],short,(6,))
    check('quarter',edge,long,(7,))
    check('half',[edge[0],(u(3),(0,0,F(1,2),F(1,2))),edge[-1]],short)
    check('p nonvertex',[(bar,bar)],[191],(0,))
    check('whole simplex directions',[(bar,bar),*vertices[:3]],[195,194,193,192,191])
    check('four centers',vertices,[195,194,193,192,191,191,191,191,191,191,191,190])
    check('mixed 1,3',[(u(1),bar),(u(3),bar)],[195,194,193,192,191,191,191,190],(7,))
    fix=lambda q:(u(3),tuple(map(F,q)))
    jump('first arc',list(map(fix,[(0,0,'1/4','3/4'),(0,0,'1/2','1/2'),(0,0,1,0)])),F(7,48))
    jump('extra term',list(map(fix,[('1/2',0,0,'1/2'),('1/2','1/16','3/16','1/4'),(0,'1/6',0,'5/6')])),F(1,8))
    jump('sharp extra',list(map(fix,[('2/3',0,0,'1/3'),('2/3','1/12','1/4',0),(0,'2/9',0,'7/9')])),F(5,36))
    for h in I:
        rows=[table(u(h),u(k)) for k in I]
        s=problem(rows)
        assert s['b']==(5 if h==1 else 7)
        implement(rows,s,s['b'])
        counts['stars']+=1
    # Cover all four center cases of k=0 and k=2, with both d=3,4 where possible.
    solve=runpy.run_path(str(here.parent/'route-review/subsets/directions.py'))['solve']
    patterns=set()
    for rhs in product(range(-2,3),repeat=3):
        if not any(rhs):continue
        a,b,c=rhs
        changes=tuple(e for e,r in zip(combinations(I,2),(a,b,-a-b,c,a-c,b+c)) if r)
        patterns.add(changes)
        for h in I:
            d=len(set().union(*changes))
            k=sum(h in e for e in changes)
            key=h,d,k
            if key in counts:continue
            v=solve(rhs)
            q=[F(1,4)+x/(4*max(map(abs,v))) for x in v]
            rows=[table(u(h),p) for p in (bar,q)]
            s=problem(rows)
            assert len(s['d'])==d and s['k']==k
            assert s['b']==d+(int(k>0) if h==1 else k)
            assert s['N0']==190+d+int(not(k==0 or (h==1 and k==2)))
            for r in range(s['b']+1):
                machines,_=implement(rows,s,r)
                counts['directions']+=len(machines)
                for t,l in machines:serialize(t,l)
            counts[key]=1
    assert len(patterns)==14
    assert sum(type(k)==tuple for k in counts)==16
    for bad in ([],[[[1,0,0,0],[0,0,1.0,0]]],[[[0,0,-1,2],[0,1,0,0]]],[[[1,1,0,0],[0,1,0,0]]]):
        try:profiles(bad)
        except ValueError:pass
        else:raise AssertionError(bad)
    print('PASS all costs, 16 center types, three jumps and malformed inputs',dict(counts))
if __name__=='__main__':main()
