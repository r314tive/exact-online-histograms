"""Independent exact checks of seed parameters used by the hand argument."""
from pathlib import Path
from itertools import product, permutations, combinations_with_replacement
from fractions import Fraction as Q
import hashlib,sys,runpy,os,platform
assert __debug__ and os.nice(0)>=15
wd=Path(__file__).resolve().parent
r=runpy.run_path(str(wd/'verify.py'))
A,I,P,E,M,original,lift=map(r.get,('A','I','P','E','M','original','lift'))
T,S=r['r']['T'],r['r']['S']
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
for f in (Path(__file__),wd/'construct.py',wd/'verify.py',wd/'zero188.json.gz',wd/'zero189.json.gz'):
    print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name)
for n,v in [(188,20),(189,38)]:
    for p,q in product(range(4),repeat=2):
        laws={l:lift(y)for l,y in original(n,p,q).items()}
        assert laws[137][-2,'0134']==1
        for l,s,a,b in [(13,'00034',3,4),(7,'00013',1,3)]:
            assert laws[l][-1,s]==Q(3,5)and laws[l][-2,T(a)]==laws[l][-2,T(b)]==Q(1,5)
        assert [m*laws[l][-2,'0013']for l,m in [(172,324),(173,540),(182,324),(183,540)]]==[v,v,0,144]
        assert laws[172][-2,'0134']*324==50-v
        for i in I:
            e,g=laws[E[i]],laws[E[i]+1]
            a=sum(M[i]*(e[-2,T(j)]+e[-1,S(i,j)])for j in I if j!=i)
            assert a==[182,250,288,288][i-1],(a,i)
            for j in I:
                if i==j:continue
                u=27+3*P[q][i-1]+9*P[q][j-1]
                assert M[i]*e[-2,T(j)]==u
                s=S(i,j)
                assert M[i]*e[-1,s]+540*g[-1,s]==108
                assert M[i]*e[-1,s]+M[j]*laws[E[j]][-1,s]==108
                def res(c):
                    return 0 if c==i else 12*(1-P[q][j-1]-(i==q+1 and c==j))
                for c in A:
                    w=''.join(sorted(T(j)+str(c)))
                    z=res(c)if c else (res(1)+res(2))/Q(2)
                    assert M[i]*e[c,w]==u+z,(n,i,j,c,p,q,M[i]*e[c,w],u,z)
                    assert M[i]*e[c,w]+540*g[c,w]==72
    print('PASS 16 p,q vertices, 4 pairs, 5 inputs, fixed labels 7 13 137, V, totals and residuals',n,v)
