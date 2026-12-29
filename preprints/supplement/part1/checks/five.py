"""Exact upper certificate for D=5, m=K=2. No hidden oracle. Uses integer counts only."""
from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
def h(s):return ''.join(sorted(s))
def law(s):
    v=Counter(h(a) for a in combinations(s,min(2,len(s))))
    return {k:F(n,sum(v.values())) for k,n in v.items()}
def unavoidable(c):
    laws=[law(c+x) for x in 'AB']
    return 1-sum(min(v.get(t,0) for v in laws) for t in laws[0])
def play(a,t):
    # The only accesses to the input are calls of read(i).
    visited=[]
    def read(i):
        assert not visited or i>visited[-1]
        visited.append(i)
        return a[i-1]
    A=read(1);B='AB'.replace(A,'');second=read(2)
    result=[A,h(A+second)]
    u=v=None
    if second==B:
        if t>=20:u=read(3)
        result.append(h(u+u) if u else h(A+B))
        if (15<=t<20 or 25<=t<30):v=read(4)
        result.append(h(u+v) if u and v else h((u or v)*2) if (u or v) else h(A+B))
        if not u and not v:row=(12,A+B,'zz')
        elif u and v and u!=v:row=(4,A+B,'zz')
        else:
            c=u or v
            row=(3,c+c,c+'z')
        j=t if t<15 else t%5
    else:
        if t>=10:u=read(3)
        result.append(h(A+(u or A)))
        if t<5:
            result.append(A+A); row=(3,A+A,A+'z');j=t
        elif t<10:
            v=read(4);result.append(h(A+v))
            row=(4,A+A,A+'z') if v==A else (4,A+B,'zz');j=t-5
        elif t<(20 if u==A else 25):
            result.append(h(A+u));row=(6,A+A,A+'z') if u==A else (12,A+B,'zz');j=t-10
        else:
            v=read(4);result.append(h(A+v) if u==A else v+v)
            row={A+A:(5,A+A,A+'z'),A+B:(8,A+B,'zz'),B+A:(2,A+A,A+'z'),B+B:(3,B+B,B+'z')}[u+v]
            j=t-(20 if u==A else 25)
    k,no,yes=row
    result.append(h(no if j<k else yes.replace('z',read(5))))
    return result,visited
gap={}
decision={};output={}
checks=0
for word in map(''.join,product('AB',repeat=5)):
    paths=[play(word,t) for t in range(30)]
    for t,(res,seen) in enumerate(paths):
        history=()
        for i in range(1,6):
            assert decision.setdefault((i,t,history),i in seen)==(i in seen)
            if i in seen:history+=((i,word[i-1]),)
            assert output.setdefault((i,t,history),res[i-1])==res[i-1]
    diffs=[]
    for i in range(1,6):
        actual=Counter(res[i-1] for res,_ in paths)
        assert {k:F(n,30) for k,n in actual.items()}==law(word[:i])
        p=F(sum(i in seen for _,seen in paths),30)
        diff=p-unavoidable(word[:i-1])
        assert diff==(F(1,15) if i==5 and word[:4].count('A')==2 else 0)
        if i>=2:
            q=word[:i-1]
            assert unavoidable(q)==F(2*max(q.count("A"),q.count("B")),i*(i-1))
        diffs.append(diff);checks+=1
    gap[word]=sum(diffs)
    assert gap[word]<=F(1,15)
    print(word,'gaps',*diffs,'total',gap[word])
assert gap['AABBB']==max(gap.values())==F(1,15)
# Independent arithmetic for the hard path. Symbols refer to unordered pairs.
assert law('AABB')['BB']==F(5,30)
assert law('AABBB')['AA']==F(3,30)
assert law('AABBB')['AB']==law('AABBA')['AB']==F(18,30)
assert 'BB' not in law('AAAAB') and 'AB' not in law('AAAAA')
base=sum(unavoidable('AABBB'[:j]) for j in range(5))
assert base==F(16,5) and base+F(1,15)==F(49,15)
print('PASS 4800 decisions, shared information states',len(decision),len(output))
print('PASS',checks,'laws, worst additive gap',max(gap.values()),'AABBB exact minimum',base+F(1,15))
