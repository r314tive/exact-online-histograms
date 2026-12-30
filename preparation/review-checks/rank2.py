from fractions import Fraction as F
from math import comb
from itertools import permutations
def cross_check(K,mode):
    D=comb(K+3,K); d=F((K-1)*(6-K),6); q=F((K-1)*d,(K-2)*D)
    M=F((K-1)*(K+3),3); X=F(K*(K+3),6); p=F(K+3,3); W=F((K+1)*(K+3),3)
    all_letters=range(K)
    for i,j in permutations(all_letters,2):
        eta=D*q*(1 if mode.startswith('full') else F(1,2))
        if mode=='singleton':
            gs=[g for g in all_letters if g!=j]
            m=D-(p+X+W)
            def available(g,c): return 3-(c==g)-(c!=g)*(1+d/(K-len({j,c})))
        elif mode=='pair':
            gs=[g for g in all_letters if g!=i and g!=j]
            m=D-(K+3+2*M)
            def available(g,c): return 4-2*(c==g)-(c!=g)*(1+d/(K-len({i,c}))+d/(K-len({j,c})))
        else:
            gs=[g for g in all_letters if g!=i and g!=j]
            m=D-(p+3*X)
            def available(g,c): return 3-(c==g)
        assert len(gs)>=2 and m>=2*eta
        u,v=gs[:2]
        for g in (u,v):
            old=[available(g,c) for c in all_letters]
            new=[a-eta for a in old]
            first=[eta*int((c==0)==(g==u)) for c in all_letters]
            second=[eta*int((c==0)==(g==v)) for c in all_letters]
            assert min(new)>=0 and min(first)==min(second)==0
            assert old==[x+y+z for x,y,z in zip(new,first,second)]
            assert min(old)-min(new)==eta
    print(K,mode,"m",m,"min old",min(old),"eta",eta,"loss",2*eta/D)
for K in [4,5]:
    for mode in ('singleton','pair','full'):
        cross_check(K,mode)
