"""Finite exact examples for the observation and mask refinements. Uses only Python's standard library."""
from fractions import Fraction as Q
from itertools import product

hmax=Q(1,21)
q,s=Q(1,6),Q(2,7)
count=0
for l,h in [(0,0),(0,hmax),(hmax/2,hmax),(hmax,hmax),(hmax/2,hmax/2+Q(1,10**18))]:
    for cp,cm in product((0,hmax),repeat=2):
        if l==h and (cp or cm): continue
        for x in {Q(0),l/2,l,h/2,h}:
            for eta in [0,1,Q(1,4),Q(1,64),Q(1,4**40)]:
                if cp*eta>h-x: continue
                for score in [0,1,2,Q(4,3)]:
                    f,g=h+cp*(score-eta),l-cm*(score-eta)
                    for target in [1-f,s-f,q-g,0]:
                        assert 0<=target<=1-x
                        assert 0<=target/(1-x)<=1
                        count+=1
print("Output-only alternative, exact rate checks",count)

count=0
for t in (Q(1,84),Q(1,336),Q(1,2)):
    vals = (0,t/2,t,2*t,Q(1,2),1-t,1-t/2,1)
    def mask(x): return (x>=t,1-x>=t)
    assert len(set(map(mask,vals)))<=3
    for a,b in product(vals,repeat=2):
        if mask(a)==mask(b):
            assert t*b<=t*t+a and t*(1-b)<=t*t+1-a
            count+=1
print("Paired-coordinate mask examples",count)
for r in range(9,257):
    d0=(3**r-1).bit_length()
    for d in (r,d0):
        assert 2*d+19<=4*d+12
        assert 4*d+12< Q(32*r,5)+16
        if d==r:
            assert 4*d+12 == 4*r+12
print("Localized state estimate, r=9..256 passed.")
